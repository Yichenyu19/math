"""生成支持浅色和深色背景的数学插图，运行时只使用 Python 标准库。"""
from html import escape
from math import cos, sin, tau
from pathlib import Path
import sys

OUT = Path(__file__).resolve().parents[1] / "assets"
SERIF = "Georgia, 'Times New Roman', serif"
SANS = "Arial, Helvetica, sans-serif"
data = {}


def pt(x, y):
    return f"{x:.2f},{y:.2f}"


def polar(cx, cy, radius, t):
    return cx + radius * cos(t), cy + radius * sin(t)


def start(title, height=336):
    global a
    a = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 {height}" role="img">',
         f'<title>{escape(title)}</title>', f'<rect width="1200" height="{height}" rx="14" fill="{bg}"/>']


def finish(name):
    data[name + ("-dark" if dark else "") + ".svg"] = "\n".join(a + ["</svg>"]) + "\n"


def path(d, color, w=1, opacity=1, fill="none", extra=""):
    a.append(f'<path d="{d}" fill="{fill}" stroke="{color}" stroke-width="{w}" '
             f'opacity="{opacity}" stroke-linecap="round" stroke-linejoin="round"{extra}/>')


def line(x, y, u, v, c, w=1, op=1):
    path(f"M{pt(x,y)} L{pt(u,v)}", c, w, op)


def circle(x, y, r, c, edge="none", w=1, op=1):
    a.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{c}" stroke="{edge}" '
             f'stroke-width="{w}" opacity="{op}"/>')


def label(x, y, s, size, c, family=SANS, anchor="middle", space=0, style="normal", weight=400):
    a.append(f'<text x="{x}" y="{y}" fill="{c}" font-family="{family}" font-size="{size}" '
             f'font-weight="{weight}" font-style="{style}" text-anchor="{anchor}" '
             f'letter-spacing="{space}">{escape(str(s))}</text>')


def cover(title, sub):
    start(title + " · Zhen Wang", 360)
    for i in range(27):
        for j in range(9):
            circle(586 + i*23, 23+j*39, 1.1, ink, op=.14)
    for i in range(4):
        line(62+i*12, 57, 62+i*12, 81-i*4, (teal, teal, gold, ink)[i], 5)
    label(128, 77, "ZHEN WANG", 23, teal, anchor="start", space=5, weight=700)
    label(54, 205, title, 96, ink, SERIF, "start", -3, "italic")
    line(62, 249, 127, 249, gold, 4)
    label(62, 304, sub, 23, ink, anchor="start", space=3)


def theme(night):
    global bg, ink, teal, gold, muted, dark
    dark = night
    bg, ink, teal, gold, muted = (
        ("#0c2035", "#fff6df", "#64dfcf", "#ffc263", "#abbed1") if dark
        else ("#f4f5ef", "#102d49", "#007369", "#ad5807", "#465f75")
    )


def save():
    for key, content in data.items():
        target = OUT / key
        if "--check" in sys.argv:
            if target.read_bytes() != content.encode("utf-8"):
                raise ValueError(f"Stale figure: {key}")
        else:
            target.write_text(content, encoding="utf-8", newline="\n")
    print("Figures:", len(data))

def irreducible_inputs(n):
    # 逐一检验 F²+T 在二元域的所有可能首一因子，位 i 表示 T 的 i 次项。
    good = []
    for low in range(1 << n):
        f = (1 << n) + low
        y = 2 + sum(((f >> i) & 1) << (2*i) for i in range(n+1))
        for d in range(2, 1 << (n+1)):
            rem = y
            while rem.bit_length() >= d.bit_length():
                rem ^= d << (rem.bit_length() - d.bit_length())
            if rem == 0:
                break
        else:
            good.append(low)
    return good


def field_cover():
    cover("Mathematics", "PROOFS   /   LEAN 4   /   COMPUTATION")
    cx, cy = 904, 180
    for r in (55, 74, 97, 120, 146, 168, 192, 215, 250):
        circle(cx, cy, r, "none", teal, 1, .25)
    for j in range(128):
        t = tau*j/128
        x, y = polar(cx, cy, 159, t)
        u, v = polar(cx, cy, 159, 2*t)
        path(f"M{pt(x,y)} Q{pt(*polar(cx,cy,65,t+.46))} {pt(u,v)}",
             teal, 1.55, .45 if dark else .42)
        line(*polar(cx,cy,164,t), *polar(cx,cy,172 if j%8==0 else 167,t), ink, 1.3, .6)
    for j in values[7]:
        t = tau*j/128
        x,y = polar(cx,cy,159,t)
        u,v = polar(cx,cy,159,t*2)
        path(f"M{pt(x,y)} Q{pt(*polar(cx,cy,65,t+.46))} {pt(u,v)}",gold,2.8)
        circle(x,y,5.6,gold,bg,2)
    for i in range(21):
        h = i/20
        path(f"M{pt(525+70*h,365)} C{pt(680+60*h,272)} {pt(530+100*h,33-80*h)} {pt(870-50*h,-15)}",
             teal, 1.6, .14+.45*h)
        path(f"M{pt(996+85*h,380)} Q{pt(1115+20*h,300)} {pt(1240,91+125*h)}", gold, 1.1, .28)
    finish("cover")


def plot():
    start("F² + T over the binary field · exact counts and main term", 382)
    label(52,76,"F² + T",55,ink,SERIF,"start",style="italic")
    label(53,126,"𝔽₂[T]",32,teal,SERIF,"start")
    label(53,248,"N(n)",36,teal,SERIF,"start")
    line(56,279,103,279,gold,4)
    label(52,330,"2ⁿ / (2n)",33,gold,SERIF,"start")
    def y(z):
        return 309-z*3.95
    for z in (0,20,40,60):
        line(283,y(z),1152,y(z),muted,1.4,.35)
        label(267,y(z)+7,z,23,muted,anchor="end")
    points = []
    for n in range(2,11):
        x=337+(n-2)*96
        hit=len(values[n])
        line(x,y(0),x,y(hit),teal,25,.25)
        circle(x,y(hit),7,teal)
        label(x,y(hit)-22,hit,28,ink,weight=600)
        label(x,354,n,26,muted)
        points.append(pt(x,y(2**n/(2*n))))
    label(1150,354,"n",28,ink,SERIF,style="italic")
    path("M"+" L".join(points),gold,3,extra=' stroke-dasharray="8 7"')
    finish("quadratics")


def sieve():
    start("Divisibility of integers from 1 through 24",328)
    for j,d in enumerate([2,3,5,7,11]):
        y=93+j*47
        label(75,y+8,d,26,teal,weight=600)
        for n in range(1,25):
            x=118+43*n
            if not j:
                label(x,48,n,23,muted)
            if n%d==0:
                circle(x,y,14,gold if n==d else teal)
                if n==d:
                    circle(x,y,5,bg)
            else:
                circle(x,y,3.4,muted,op=.38)
    label(73,48,"p",30,ink,SERIF,style="italic")
    line(119,22,119,302,muted,1.3,.5)
    finish("sieve")


def tableau():
    start("One full column added to a Latin tableau", 344)
    L=[[1,2,3],[2,3,1],[3,1,2]]
    R=[[1,2,3,4],[2,3,4,1],[3,4,1,2]]
    for x0,rows in [(147,L),(738,R)]:
        for j,row in enumerate(rows):
            assert sorted(row)==list(range(1,len(row)+1))
            for i,n in enumerate(row):
                assert len(set(col[i] for col in rows))==3
                x,y=x0+i*84,53+j*84
                c=gold if i==3 else teal
                a.append(f'<rect x="{x}" y="{y}" width="75" height="75" rx="9" fill="{c}" fill-opacity=".13" stroke="{c}" stroke-width="2"/>')
                label(x+37,y+51,n,43,ink,SERIF)
    path("M477,175 H658 l-21,-21 M658,175 l-21,21",teal,5)
    label(565,139,"+ 1",37,gold,SERIF)
    finish("tableaux")


def cohn():
    start("A nonzero element in the kernel of the canonical map")
    for x,name in [(244,"L"),(950,"U(L)")]:
        circle(x,168,135,"none",teal,2.5)
        for j in range(1,5):
            circle(x,168,135-17*j,"none",teal,1,.15)
        label(x,92,name,38,ink,SERIF,style="italic")
    for x,y in [(206,176),(281,244)]:
        circle(x,y,10,gold if y==176 else teal)
        path(f"M{x+15},{y} C470,{y} 675,185 932,185",gold if y==176 else teal,3.5)
    path("M910,172 L932,185 910,198",teal,4)
    circle(950,185,11,teal)
    label(201,150,"Λₚ ≠ 0",33,ink,SERIF)
    label(280,284,"0",32,ink,SERIF)
    label(952,235,"0",40,ink,SERIF)
    label(605,132,"ι",58,ink,SERIF,style="italic")
    finish("kernel")


def valtr():
    start("A convex subset of a planar point set",366)
    pts=[(i*269%997+102,(i*i*67+83*i)%251+57) for i in range(1,62)]
    def chain(points):
        result=[]
        for x,y in points:
            while len(result)>1:
                u,v=result[-2]
                w,z=result[-1]
                if (w-u)*(y-v)-(z-v)*(x-u)>0:
                    break
                result.pop()
            result.append((x,y))
        return result[:-1]
    hull=chain(sorted(pts))+chain(sorted(pts,reverse=True))
    path("M"+" L".join(pt(*p) for p in hull)+" Z",teal,3.5,1,teal,' fill-opacity=".07"')
    for x,y in pts:
        if (x,y) not in hull:
            circle(x,y,5,muted,op=.70)
    for x,y in hull:
        circle(x,y,9,gold,bg,2)
    finish("convex")


def dips():
    start("Seven shifted Kronecker coefficients",356)
    vals=[1,2,6,5,6,2,1]
    points=[(108+164*i,283-36*v) for i,v in enumerate(vals)]
    line(71,290,1132,290,muted,1.5,.6)
    path("M436,67 L764,67",muted,2,.65,extra=' stroke-dasharray="7 9"')
    for i,(x,y) in enumerate(points):
        line(x,288,x,y,teal,20,.15)
        if i:
            line(*points[i-1],x,y,gold if i in (3,4) else teal,5)
    for i,(x,y) in enumerate(points):
        c=gold if i==3 else teal
        circle(x,y,11,c,bg,3)
        label(x,y-22,vals[i],36,c,weight=700)
        label(x,330,i,26,muted)
    label(1140,330,"h",32,ink,SERIF,style="italic")
    finish("dip")


if __name__ == "__main__":
    values = {n:irreducible_inputs(n) for n in range(2,11)}
    print("N(n):", [len(v) for v in values.values()])
    for night in (False,True):
        theme(night)
        field_cover()
        plot()
        sieve()
        tableau()
        cohn()
        valtr()
        dips()
    save()
