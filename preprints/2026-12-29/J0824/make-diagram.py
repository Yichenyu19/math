import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.path import Path
from matplotlib.patches import PathPatch, Circle, Arc

mpl.rcParams['font.family']='DejaVu Sans'
fig,axes=plt.subplots(1,2,figsize=(7.6,3.6))
blue='#174A77';orange='#C76E22'; gray='#999999';green='#27815B'
def pt(a,r=1.): 
    a=np.deg2rad(a); return np.array([r*np.cos(a),r*np.sin(a)])
def curve(ax,points,color,lw=1.8):
    codes=[Path.MOVETO]+[Path.CURVE4]*(len(points)-1)
    ax.add_patch(PathPatch(Path(points,codes),fill=False,color=color,lw=lw))
def line(ax,a,b,color=blue,lw=1.8):
    ax.plot([a[0],b[0]],[a[1],b[1]],color=color,lw=lw)
deep=(22,105,184,288); shallow=[(48,80),(56,70),(218,254)]
for i,ax in enumerate(axes):
    ax.add_patch(Circle((0,0),1,fill=False,edgecolor='black',lw=1.1))
    ax.scatter([0],[0],color='black',s=15,zorder=10)
    ax.set_aspect('equal');ax.set_xlim(-1.25,1.25);ax.set_ylim(-1.22,1.24);ax.axis('off')
    for a in deep: ax.plot(*pt(a),'o',color=blue,ms=4,zorder=8)
    for a,b in shallow:
        ax.plot(*pt(a),'o',color=orange,ms=2.8,zorder=8)
        ax.plot(*pt(b),'o',color=orange,ms=2.8,zorder=8)
    for a,label in zip(deep,['a','b','c','d']):
        x=pt(a,1.11);ax.text(x[0],x[1],label,ha='center',va='center',fontsize=11)
# left: rounded near-apex deep crosscuts, two shallow nested cap curves.
ax=axes[0]
curve(ax,[pt(22),pt(22,.12),pt(105,.12),pt(105)],blue)
curve(ax,[pt(184),pt(184,.14),pt(288,.14),pt(288)],blue)
for a,b in shallow:
    mid=(a+b)/2
    # approximate shallow curves, nested
    scale=.91 if b-a>22 else .985
    curve(ax,[pt(a),pt(a,scale),pt(b,scale),pt(b)],orange,1.5)
ax.text(-.03,.04,'v',ha='right',va='bottom',fontsize=10)
ax.set_title('Before: persistent deep arcs',fontsize=11,loc='center')
# right retained ear chord and shallow chords, with one pair through tiny inner disk
ax=axes[1]
for a,b in shallow: line(ax,pt(a),pt(b),orange,1.5)
line(ax,pt(22),pt(105),green,2.2)
for a in deep[2:]: line(ax,pt(a),pt(a,.14),blue,1.8)
ax.add_patch(Circle((0,0),.14,fill=False,edgecolor=gray,linestyle='--',lw=1.0))
# inner arc shifted to keep apex away for drawing only.
curve(ax,[pt(184,.14),np.array([-.07,-.11]),np.array([.00,-.09]),pt(288,.14)],blue)
ax.text(.045,.06,'v',ha='left',va='bottom',fontsize=10)
ax.annotate('ear chord',xy=(.48,.59),xytext=(.97,.19),fontsize=9,
            arrowprops={'arrowstyle':'-','color':green,'lw':.8},color=green,ha='center')
ax.set_title('After: retain the matching',fontsize=11,loc='center')
fig.tight_layout(pad=.6)
fig.savefig('cone-matching.pdf',bbox_inches='tight',pad_inches=.02)
