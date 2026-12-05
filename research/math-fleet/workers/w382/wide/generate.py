"""Generate local classification proofs, physical dual certificates and their exhaustive join."""
import gzip
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
CAP = [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11]
PIECES = [[]] + [[n] for n in range(1, 18)]
for n in range(18, 46):
    j = min(range(1, 18), key=lambda i: (CAP[i]+CAP[n-i],len(PIECES[n-i]),-i))
    CAP.append(CAP[j]+CAP[n-j])
    PIECES.append([j, *PIECES[n-j]])

NS = "Erdos142Interval90.Wide"
OPENS = "open FourTermInterval FourTermInterval.Extrema FourTermInterval.AffineCover Erdos142Interval90.AdjacentHalves"
FLAGS = "set_option maxHeartbeats 0\nset_option maxRecDepth 65536\n"

def header(modules):
    return "".join("import "+m+"\n" for m in modules)+f"\nnamespace {NS}\n"+OPENS+"\n"+FLAGS

END = f"end {NS}\n"

def base(build, upper=40):
    template=(HERE/"WideBase.lean.in").read_text()
    (build/"WideBase.lean").write_text(template.replace("CAP_TABLE",str(CAP)).replace("PIECE_TABLE",str(PIECES)).replace("UPPER_LIMIT",str(upper)).replace("DENSE_LIMIT",str(upper//2+1)))

def body_mask(half, m, t, yes, no, upper):
    if t[0]=="s":
        _,i,on,off=t
        assert half<=i<2*half and not (yes|no)>>i&1
        return body_mask(half,m,on,yes|(1<<i),no,upper)+body_mask(half,m,off,yes,no|(1<<i),upper)
    tag,den,rows=t
    assert tag=="l" and type(den) is int and den>=0
    coeff=[0]*(2*half);cost=0
    for a,d,w,cap,v in rows:
        assert (w,cap) in ((4,3),(12,8),(18,11),(24,14)) and 0<=a and d>0 and a+(w-1)*d<2*half and v>0
        for k in range(w):coeff[a+k*d]+=v
        cost+=cap*v
    assert cost+sum(max(0,den-v) for i,v in enumerate(coeff) if not no>>i&1)<(upper+1)*den+sum(max(0,v-den) for i,v in enumerate(coeff) if yes>>i&1)
    return 1

class Domain:
    def __init__(self, half, folder=None):
        self.half=half
        folder=folder or (HERE.parent/"short")
        self.receipt=json.loads((folder/f"width-{2*half}.json").read_bytes())
        self.upper=self.receipt["upper"]
        self.threshold=self.upper//2+1
        raw=(folder/f"physical{half}.jsonl.gz").read_bytes()
        assert hashlib.sha256(raw).hexdigest()==self.receipt["physical_sha256"]
        self.words={}
        leaves=0
        for line in gzip.decompress(raw).splitlines():
            m,t=json.loads(line)
            assert m not in self.words and m.bit_count()>=self.threshold and m<(1<<half)
            assert not any(m&m>>d&m>>(2*d)&m>>(3*d) for d in range(1,(half-1)//3+1))
            self.words[m]=t
            leaves+=body_mask(half,m,t,m,((1<<half)-1)^m,self.upper)
        assert list(self.words)==sorted(self.words)
        assert len(self.words)==self.receipt["verified"]["profiles"] and leaves==self.receipt["verified"]["leaves"]
        self.trips=[[sum(1<<(i-k*d) for k in (1,2,3)) for d in range(1,i//3+1)] for i in range(half)]

    def children(self,p):
        i,m,need=p
        if i==self.half or need>CAP[self.half-i]:return None,None
        off=(i+1,m,need)
        if any((m&t)==t for t in self.trips[i]):return off,None
        return off,(i+1,m|(1<<i),max(0,need-1))

    def front(self):
        roots=[]
        def visit(p,words):
            i=p[0];a,b=self.children(p)
            if not a or (i>=8 and len(words)<=18):
                roots.append((p,words))
                return
            bit=1<<i
            visit(a,[m for m in words if not m&bit])
            chosen=[m for m in words if m&bit]
            if b:visit(b,chosen)
            else:assert not chosen
        visit((0,0,self.threshold),list(self.words))
        return roots

    def census(self,p,found):
        a,b=self.children(p)
        if not a:
            if p[0]==self.half and p[2]==0:found.add(p[1])
            return 1
        return 1+self.census(a,found)+(self.census(b,found) if b else 0)

    def plan(self,lanes):
        front=self.front();weights=[]
        for p,words in front:
            hits=set();weights.append(self.census(p,hits));assert hits==set(words)
        groups=[[] for _ in range(lanes)];loads=[0]*lanes
        for j,size in sorted(enumerate(weights),key=lambda pair:-pair[1]):
            dest=min(range(lanes),key=loads.__getitem__)
            groups[dest].append(j);loads[dest]+=size
        return dict(half=self.half,lanes=lanes,roots=[p for p,words in front],counts=[len(words) for p,words in front],
                    weights=weights,bins=list(map(sorted,groups)),loads=loads,profiles=len(self.words))

    def args(self,p):
        i,m,need=p
        prior=[j for j in reversed(range(i)) if m>>j&1]
        return f"{self.half-i} {i} {prior} {m} {need}"

    def stem(self,index):
        return f"Wide{2*self.half}Front{index:05}"

    def family(self,index,words,build):
        h=self.half
        name=self.stem(index)+"Family"
        lines=[header(["WideBase"]),"namespace "+name,f"def members : List Nat := {words}"]
        for j,m in enumerate(words):
            counter=0
            def prove(t,ys,ns):
                nonlocal counter
                if t[0]=="s":
                    _,i,on,off=t
                    l=prove(on,[i]+ys,ns);r=prove(off,ys,[i]+ns)
                    body=f"branch_split {i} {l} {r}"
                else:
                    _,den,rows=t
                    literal=",".join("⟨"+",".join(map(str,r))+"⟩" for r in rows)
                    body=f"branch_leaf (.dual {den} [{literal}]) (by decide +kernel)"
                nm=f"cell{j}_{counter}";counter+=1
                yes="".join(str(i)+"::" for i in ys)+f"Erdos142Interval90.Wide.sites {h} {m} true"
                no="".join(str(i)+"::" for i in ns)+f"Erdos142Interval90.Wide.sites {h} {m} false"
                lines.append(f"private theorem {nm} : ConditionalBranch bounds {2*h} {self.upper} ({yes}) ({no}) :=\n  {body}")
                return nm
            finished=prove(self.words[m],[],[])
            lines.append(f"private theorem hit{j} {{s : Nat → Bool}} (free : Free s {2*h}) (hm : mask s 0 {h} = {m}) :\n    count s 0 {2*h} ≤ {self.upper} :=\n  {finished} bounds_sound s free (fun _ q => known_site hm q) (fun _ q => known_site hm q)")
        if not words:
            lines.append(f"theorem family : Family {h} members := empty_family {h}")
        else:
            proof=["  intro s free member","  simp only [members,List.mem_cons,List.not_mem_nil,or_false] at member"]
            if len(words)==1:proof.append("  exact hit0 free member")
            else:
                proof.append("  rcases member with "+" | ".join("h"+str(i) for i in range(len(words))))
                proof.extend(f"  · exact hit{i} free h{i}" for i in range(len(words)))
            lines.append(f"theorem family : Family {h} members := by\n"+"\n".join(proof))
        (build/(name+".lean")).write_text("\n\n".join(lines)+"\nend "+name+"\n"+END)
        return name

    def classifier(self,index,p,words,build):
        stem=self.stem(index);family=self.family(index,words,build)
        def expr(q):return "classify caps "+family+".members "+self.args(q)+" = true"
        leaves=[];joins=[]
        def emit(node):
            _,q,name=node
            if name:return name
            name=f"{stem}_leaf{len(leaves)}"
            leaves.append(f"theorem {name} : {expr(q)} := by decide +kernel")
            return name
        def walk(q):
            a,b=self.children(q)
            if not a:return 1,q,None
            x=walk(a);y=walk(b) if b else None
            cost=1+x[0]+(y[0] if y else 0)
            if cost<=1000:return cost,q,None
            left=emit(x);right="Or.inr "+emit(y) if y else "Or.inl (by decide +kernel)"
            name=f"{stem}_join{len(joins)}"
            joins.append(f"private theorem {name} : {expr(q)} :=\n  fork {left} (Bool.or_eq_true_iff.mpr ({right}))")
            return cost,q,name
        root=emit(walk(tuple(p)))
        modules=[family]
        for j in range(0,len(leaves),24):
            nm=stem+f"Part{j//24:03}"
            (build/(nm+".lean")).write_text(header([family])+"\n\n".join(leaves[j:j+24])+"\n"+END)
            modules.append(nm)
        text=header(modules)+"\n\n".join(joins)+f"\n\ntheorem {stem}_safe : Safe {self.half} {self.args(p)} :=\n  close (by decide) (by decide) {root} {family}.family\n"
        (build/(stem+".lean")).write_text(text+END)
        return modules+[stem]

    def join(self,plan,build):
        h=self.half;ids={tuple(p):i for i,p in enumerate(plan["roots"])}
        modules=[];target="Wide"+str(2*h);outer=[]
        def process(q,lines,outermost=False):
            if q in ids:return self.stem(ids[q])+"_safe"
            if outermost and q[0]==5:
                name=target+f"Top{q[1]:02}";entries=[]
                indexes=[j for p,j in ids.items() if p[0]>=5 and p[1]&31==q[1]]
                root=process(q,entries)
                text=header([self.stem(i) for i in indexes])+"\n\n".join(entries)+f"\ntheorem {name}_safe : Safe {h} {self.args(q)} := {root}\n"
                (build/(name+".lean")).write_text(text+END);modules.append(name)
                return name+"_safe"
            a,b=self.children(q);x=process(a,lines,outermost)
            y="Or.inr "+process(b,lines,outermost) if b else "Or.inl (by decide +kernel)"
            name=f"prefix{q[0]}x{q[1]}"
            lines.append(f"private theorem {name} : Safe {h} {self.args(q)} :=\n  step (by decide) {x} ({y})")
            return name
        root=process((0,0,self.threshold),outer,True)
        nm=target+"Complete";extras=[self.stem(i) for p,i in ids.items() if p[0]<5]
        text=header(modules+extras)+"\n\n".join(outer)+f"\ntheorem upper{h*2} : FourTermInterval.Endpoint.Upper {2*h} {self.upper} := upper {root}\n"
        text+=f"theorem through{h*2} {{n : Nat}} (hn : n ≤ {2*h}) : FourTermInterval.Endpoint.Upper n {self.upper} :=\n  FourTermInterval.Endpoint.shorter hn upper{h*2}\n"
        (build/(nm+".lean")).write_text(text+END)
        return modules+[nm]
