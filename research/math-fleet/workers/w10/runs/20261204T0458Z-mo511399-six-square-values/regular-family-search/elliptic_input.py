from generate import curve
import argparse
p=argparse.ArgumentParser()
p.add_argument('input');p.add_argument('radius',type=int)
args=p.parse_args()
for line in open(args.input):
    family,ks,ceil,_,_,count,*values=line.split()
    k=int(ks); xs=list(map(int,values))
    b,c,known=curve(family,k)
    gens={'double':[0], 'sadowski4':[0,known[0],known[1]], 'andrasek4':[0,known[1],known[2]], 'pell4':[0,*known[:3]]}[family] if len(known)>=3 else [0]
    gens=list(dict.fromkeys(gens+sorted(set(xs)-set(known))))
    print(family,k,1,b,c,args.radius,len(xs),*xs,len(gens),*gens)
