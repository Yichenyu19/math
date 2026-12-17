from pathlib import Path
from collections import Counter
import sys, re
import fitz
from PIL import Image,ImageOps,ImageDraw
if len(sys.argv) != 4:
    raise SystemExit("Usage: audit-pdf.py EN_BUILD ZH_BUILD AUDIT_OUTPUT")
ens, zhs, qa = map(Path, sys.argv[1:])
qa.mkdir(parents=True, exist_ok=True)
def labels(s):
    s=(s/'main.aux').read_text()
    return dict(re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]*)}',s))
a,b=labels(ens),labels(zhs)
assert a==b, (set(a)-set(b),set(b)-set(a),[(k,a[k],b[k]) for k in set(a)&set(b) if a[k]!=b[k]])
print('Numbered-label concordance:',len(a), 'identical IDs and numbers')
for k in ['thm:main','cor:zero','t:main','p:law','p:upper','lem:dyadic-primes']:
    print(k,a[k])
for lang,build in [('en',ens),('zh',zhs)]:
    path=build/'main.pdf'
    doc=fitz.open(path)
    W,H=160,208
    page_samples=Image.new('RGB',(6*(W+12),((len(doc)+5)//6)*(H+17)),'#dddddd')
    draw=ImageDraw.Draw(page_samples)
    alltext=[]
    nlinks=Counter()
    for i,page in enumerate(doc):
        lines=page.get_text('dict')['blocks']
        bad=[]
        for obj in lines:
            if obj.get('type')==0 and obj['bbox'][2]>page.rect.width-15:
                bad.append(obj['bbox'])
        assert not bad,(lang,i+1,bad)
        links=page.get_links()
        nlinks.update(x['kind'] for x in links)
        assert all(x['kind']!=fitz.LINK_GOTO or 0<=x['page']<len(doc) for x in links),(lang,i+1)
        text=page.get_text()
        assert text.strip() and '\uFFFD' not in text,(lang,i+1)
        alltext.append(text)
        pix=page.get_pixmap(matrix=fitz.Matrix(.27,.27),alpha=False)
        im=Image.frombytes('RGB',[pix.width,pix.height],pix.samples)
        im.thumbnail((W,H))
        x=(i%6)*(W+12); y=(i//6)*(H+17)
        page_samples.paste(im,(x+6,y+2))
        draw.text((x+6,y+H+2),str(i+1),fill='black')
        if i in (0,1,len(doc)-1):
            full=page.get_pixmap(matrix=fitz.Matrix(1.22,1.22),alpha=False)
            full.save(qa/f'{lang}-page-{i+1:02}.png')
    page_samples.save(qa/f'{lang}-all-pages.png')
    print(lang,len(doc),'pages;',sum(nlinks.values()),'links;',len(doc.get_toc()),'outline entries;',sum(len(s) for s in alltext),'text characters')
    print(lang,'PDF title:',doc.metadata['title'])
    log=(build/'main.log').read_text()
    for pattern in ('Overfull','Missing character','undefined references','undefined citations','multiply defined','Label(s) may have changed'):
        match=pattern.lower() in log.lower()
        print(lang,pattern,match)
        assert not match,(lang,pattern)
    assert all((build/f'pass-{i}.exit-code').read_text().strip()=='0' for i in (1,2,3))
    assert (build/'crossref-stability.diff').stat().st_size==0
