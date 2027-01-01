"""检查 Git 跟踪文件、双语导航、图像、引用元数据和校验清单。"""
import gzip
import hashlib
import io
from html.parser import HTMLParser
import json
from pathlib import Path
import posixpath
import re
import subprocess
import sys
import unicodedata
from urllib.parse import unquote, urlsplit
from xml.etree import ElementTree as ET

import jsonschema
from markdown_it import MarkdownIt
import yaml

ROOT = Path(__file__).resolve().parents[1]
SCHEMA_SHA256 = "0b8d22140da702d766df318dcff3a91af2f39521298dcf36d76315fd99cc169b"
MD = MarkdownIt("commonmark").enable("table").enable("strikethrough")
FILES = set(subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
            .decode("utf-8").rstrip("\0").split("\0"))
DIRS = {p[:i] for p in FILES for i, char in enumerate(p) if char == "/"} | {"."}
JUNK = re.compile(r"(?i)(^|/)(\.lake|__pycache__|node_modules|\.venv|\.cache|\.env)(/|$)"
                  r"|\.(?:olean|ilean|aux|out|tmp|exe|dll|pyc|zip|7z|rar|trace)(\.|$)")
PRIVATE = re.compile(r"(?i)(?:[a-z]:[\\/](?:users|temp|windows)|/(?:home|tmp)/|(?<!https://www[.]stat[.]berkeley[.]edu)/(?:users)/"
                     r"|(?:downloads|appdata)[\\/]|math[-_ ]fusion|FX0(?:1[6-9]|2[0-3])"
                     r"|gh[pousr]_[a-z0-9]{25,}|github_pat_[a-z0-9_]{20,}|sk-[a-z0-9_-]{28,}"
                     r"|-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY"
                     r"|(?:api[-_]?key|password|client_secret|cookie|access_token)\s*[:=]\s*\S{8,})")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


class HtmlLinks(HTMLParser):
    def __init__(self):
        super().__init__()
        self.urls = []

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        for k in ("href", "src", "srcset"):
            if attrs.get(k):
                self.urls.append(attrs[k])
        if tag == "img":
            require(attrs.get("alt"), "Missing image description")


def parse_doc(source):
    tokens = MD.parse(source)
    anchors = set()
    html = HtmlLinks()
    for i, t in enumerate(tokens):
        if t.type == "heading_open":
            title = "".join(c.content for c in tokens[i+1].children
                            if c.type in ("text", "code_inline"))
            slug = "".join(c for c in title.strip().lower()
                           if c in " -_" or unicodedata.category(c)[0] in "LN").replace(" ", "-")
            name = slug
            j = 0
            while name in anchors:
                j += 1
                name = f"{slug}-{j}"
            anchors.add(name)
        for child in [t, *(t.children or [])]:
            if child.type in ("html_inline", "html_block"):
                html.feed(child.content)
            if child.type in ("image", "link_open"):
                html.urls.append(child.attrGet("href") or child.attrGet("src"))
    return anchors, html.urls


def check_manifest(path, prefix, expected):
    seen = set()
    for line in (ROOT / path).read_text(encoding="utf-8").splitlines():
        h, rel = line.split(None, 1)
        target = prefix + rel
        require(target in expected and target not in seen, f"{path}: {target}")
        require(hashlib.sha256((ROOT / target).read_bytes()).hexdigest() == h, target)
        seen.add(target)
    require(seen == expected, f"{path} coverage: {expected ^ seen}")


def main():
    schema = Path(sys.argv[1]).read_bytes()
    require(hashlib.sha256(schema).hexdigest() == SCHEMA_SHA256, "CFF schema digest")
    validator = jsonschema.Draft7Validator(json.loads(schema), format_checker=jsonschema.FormatChecker())
    docs = {}
    for path in sorted(FILES):
        require(not JUNK.search(path), f"Generated file: {path}")
        blob = (ROOT / path).read_bytes()
        require(not PRIVATE.search(path) and not PRIVATE.search(blob.decode("latin1")), f"Review: {path}")
        if path.endswith(".pdf"):
            continue
        # This one published certificate is a compressed integer table. Validate
        # both its bounded canonical decompression and schema; the full tracked
        # bytes are still checked by PUBLIC_SHA256SUMS.txt below.
        if path == "preprints/2026-12-30/J1080/v3/certificates/d9/slopes.txt.gz":
            with gzip.GzipFile(fileobj=io.BytesIO(blob)) as gz:
                decoded = gz.read(9_911_971)
            require(len(decoded) == 9_911_970 and decoded.endswith(b"\n"), path)
            require(hashlib.sha256(decoded).hexdigest() ==
                    "811ab0e9c18e70480561f62a61ced2158ad45d10723f143aa0f1224161ee6839", path)
            rows = decoded.splitlines()
            require(len(rows) == 341930 and all(re.fullmatch(rb"-?\d+( -?\d+){2,3}", row)
                    for row in rows), f"Invalid integer certificate table: {path}")
            continue
        require(b"\0" not in blob, f"Unexpected binary: {path}")
        text = blob.decode("utf-8-sig")
        if path.endswith(".md"):
            docs[path] = parse_doc(text)
        if path.endswith(".cff"):
            record = yaml.safe_load(text)
            validator.validate(record)
            for r in (record, record.get("preferred-citation", record)):
                require(r["authors"] == [{"given-names": "Zhen", "family-names": "Wang",
                        "affiliation": "School of Mathematics, China University of Mining and Technology, Xuzhou, China",
                        "email": "w1957474816@gmail.com"}], path)
        if path.startswith(".github/ISSUE_TEMPLATE/") and path.endswith(".yml"):
            item = yaml.safe_load(text)
            require(item.get("name") and item.get("description") and len(item["body"]) >= 3, path)
        if path.endswith(".svg"):
            for tag in ET.fromstring(text).iter():
                require(tag.tag.split("}")[-1] in {"svg","title","rect","path","circle","text","g"}, path)
                require(not any(k.startswith("on") or k.endswith("href") for k in tag.attrib), path)

    pairs = ["README.md"]
    if "LTC" in DIRS:
        pairs += ["REPRODUCTION.md"] + [p + "/README.md" for p in
                 ("Cohn", "Valtr", "Kronecker", "LTC", "Greaves", "finite-field-prime-values")]
    else:
        pairs += ["VERIFICATION.md", "paper/README.md"]
    for en in pairs:
        zh = en[:-3] + ".zh.md"
        require(posixpath.basename(zh) in docs[en][1] and posixpath.basename(en) in docs[zh][1],
                f"Language switch: {en}")
    count = 0
    for f, (_, links) in docs.items():
        for link in links:
            url = urlsplit(link)
            if url.scheme in ("https", "http", "mailto"):
                continue
            require(not url.scheme and not url.netloc, link)
            dest = posixpath.normpath(posixpath.join(posixpath.dirname(f), unquote(url.path))) if url.path else f
            require(dest in FILES or dest in DIRS, f"{f}: {link}")
            if url.fragment and dest in docs:
                require(unquote(url.fragment) in docs[dest][0], f"{f}: {link}")
            count += 1
    full = "PUBLIC_SHA256SUMS.txt"
    check_manifest(full, "", FILES - {full})
    cp = "finite-field-prime-values/"
    if cp[:-1] in DIRS:
        sub = cp + "verification/CP20-source-SHA256SUMS.txt"
        check_manifest(sub, "", {p for p in FILES if p.startswith(cp)} - {sub})
    print(f"PASS {len(FILES)} tracked files, {len(pairs)} language pairs, {len(docs)} documents, {count} local links")


if __name__ == "__main__":
    main()
