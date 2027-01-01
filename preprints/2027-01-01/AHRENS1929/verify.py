"""Self-contained verifier of all finite Ahrens proof witnesses (Python 3)."""
from pathlib import Path
from itertools import product

base = Path(__file__).resolve().parent / "certificates"

def load(pattern, lo, hi, append=False):
    records = {}
    for name in sorted(base.glob(pattern)):
        for line in name.read_text().splitlines():
            if not line.strip() or line.startswith("#"):
                continue
            k, numbers = line.split(":")
            k = int(k)
            partners = [int(v) for v in numbers.split(",")]
            assert k not in records and len(partners) == k
            remaining = set(range(1, 2*k+1))
            pairs = []
            for b in partners:
                a = min(remaining)
                assert b > a and b in remaining
                remaining.remove(a)
                remaining.remove(b)
                pairs.append((a,b))
            assert not remaining
            d = [b-a for a,b in pairs]
            s = [a+b-1 for a,b in pairs]
            if append:
                assert len(set(d)) == len(set(s)) == k
                assert all(x % 4 != 2 for x in d)
            else:
                assert len(set(d+s)) == 2*k
                # Directly check the board, without relying on the label reduction.
                board = set()
                for a,b in pairs:
                    x,y = 2*a-1,2*b-1
                    board.update(((x,y),(-y,x),(-x,-y),(y,-x)))
                coordinates = set(range(-(4*k-1),4*k,2))
                assert len(board) == 4*k
                assert {x for x,y in board} == coordinates
                assert {y for x,y in board} == coordinates
                assert {(-y,x) for x,y in board} == board
                assert len({x+y for x,y in board}) == 4*k
                assert len({x-y for x,y in board}) == 4*k
            records[k] = pairs
    assert set(records) == set(range(lo, hi+1))
    return records

finite = load("certificates_k*.txt",3,351)
append = load("append_certificates_r*.txt",5,28,True)
print("PASS:",len(finite),"finite even-board certificates and",len(append),"append certificates.")
