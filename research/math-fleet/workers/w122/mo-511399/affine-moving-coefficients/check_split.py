"""Compare the optimized divisor census with an independent full signed-divisor pair scan."""
import itertools,json,math,subprocess,sys
from pathlib import Path
here=Path(__file__).resolve().parent
H=int(sys.argv[1])
got=subprocess.run([str(here/'split_cubic'),'2',str(H)],check=True,capture_output=True,text=True)
observed={tuple(map(int,l.split())) for l in got.stdout.splitlines()}
expected=set()
for v in range(2,H+1):
    T=2*v**3; positive=set()
    for u in range(1,math.isqrt(T)+1):
        if T%u==0:positive.update((u,T//u))
    all_d=positive|{-u for u in positive}
    for d,e in itertools.combinations(sorted(all_d),2):
        f=2-4*v-d-e
        if f<=e or d*e*f!=-T:continue
        qq=5*v-3
        if (d*e+e*f+f*d)%v:continue
        b=qq-(d*e+e*f+f*d)//v
        if b<=1:continue
        if any(w*(w-2)%v for w in (d,e,f)):continue
        xs={v-1,*[v-1+2*w+w*(w-2)//v for w in (d,e,f)]}
        if min(xs)<=0 or len(xs)!=4:continue
        c=v*b+1
        assert all(math.isqrt((1+x)*(1+b*x)*(1+c*x))**2==(1+x)*(1+b*x)*(1+c*x) for x in xs)
        expected.add((v,b,c,d,e,f,*sorted(xs)))
assert expected==observed
print(json.dumps({'v_limit':H,'verified_models':len(expected),'all_signed_divisor_pairs':True}))
