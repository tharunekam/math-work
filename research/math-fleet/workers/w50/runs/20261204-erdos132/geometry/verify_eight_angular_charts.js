"use strict";
function circularGapCensus(size,r,limit=Infinity,offset=0){
  const allMask=(1<<r)-1,seenTerm=new Map(),stat={words:0,checked:0,states:0,branches:0,terminal:0,empty:0,maxRays:0};
  const gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t}return Math.abs(a)};
  const dot=(a,b)=>a.reduce((v,x,i)=>v+x*b[i],0);
  const norm=v=>{if(!v.every(Number.isSafeInteger))throw Error("ray overflow");const g=v.reduce(gcd,0);return v.map(x=>x/g)};
  const support=v=>v.reduce((m,x,i)=>x?m|(1<<i):m,0);
  function cut(rays,values){
    const positive=[],negative=[],same=[];
    for(let i=0;i<rays.length;i++){if(values[i]>0)positive.push(i);else if(values[i]<0)negative.push(i);else same.push(rays[i]);}
    if(!positive.length||!negative.length)return null;
    const bySupport=new Map(same.map(v=>[support(v),v]));
    for(const p of positive)for(const n of negative){
      const mask=support(rays[p])|support(rays[n]);if(bySupport.has(mask))continue;
      const g=gcd(values[p],-values[n]),a=values[p]/g,b=-values[n]/g;
      const row=norm(rays[p].map((v,i)=>b*v+a*rays[n][i]));bySupport.set(mask,row);
    }
    // Every extreme ray of a linear section of the orthant has minimal support.
    const masks=[...bySupport.keys()];const out=masks.filter(x=>!masks.some(y=>x!==y&&(x&y)===y)).map(x=>bySupport.get(x));
    return out.sort((a,b)=>support(a)-support(b));
  }
  function work(word){
    const count=arr=>Array.from({length:r},(_,j)=>arr.filter(x=>x>=j).length);
    const total=count(word),arcs=[];
    for(let i=0;i<size;i++)for(let j=i+1;j<size;j++)arcs.push(count(word.slice(i,j)));
    const memo=new Set();
    function search(rays){
      const key=rays.map(a=>a.join(",")).join(";");if(memo.has(key))return;memo.add(key);stat.states++;stat.maxRays=Math.max(stat.maxRays,rays.length);
      const turn=rays.map(v=>dot(total,v)),forms=[],known=new Set();
      for(const arc of arcs){
        let raw=rays.map(v=>dot(arc,v)),flip=raw.map((v,i)=>turn[i]-v);
        const x=raw.join(","),y=flip.join(","),id=x<y?x:y;if(!known.has(id)){known.add(id);forms.push(raw);}
      }
      if(forms.length<=8){
        stat.terminal++;
        const t={word:[...word],rays,classes:forms.length};
        seenTerm.set(word.join("")+"|"+key,t);return;
      }
      const n=forms.length,links=Array.from({length:n},()=>new Map()),degrees=new Int16Array(n);
      for(let i=0;i<n;i++)for(let j=0;j<i;j++){
        const a=forms[i],b=forms[j],opts=[];
        for(let sign=0;sign<2;sign++){
          const diff=a.map((v,k)=>sign?v+b[k]-turn[k]:v-b[k]);if(diff.some(x=>x<0)&&diff.some(x=>x>0))opts.push(diff);
        }
        if(opts.length){links[i].set(j,opts);links[j].set(i,opts);degrees[i]+=opts.length;degrees[j]+=opts.length;}
      }
      const order=Array.from({length:n},(_,i)=>i).sort((a,b)=>degrees[a]-degrees[b]);
      let best=null,bestScore=Infinity;
      for(let seed=0;seed<Math.min(5,n);seed++){
        const pick=[order[seed]],used=new Set(pick);let score=0;
        while(pick.length<9){let m=-1,bestInc=Infinity;
          for(const x of order)if(!used.has(x)){const inc=pick.reduce((a,y)=>a+(links[x].get(y)?.length||0),0);if(inc<bestInc){bestInc=inc;m=x;if(!inc)break}}
          pick.push(m);used.add(m);score+=bestInc;
        }
        if(score<bestScore){best=pick;bestScore=score;}if(!score)break;
      }
      if(!bestScore){stat.empty++;return}stat.branches+=bestScore;
      for(let i=0;i<9;i++)for(let j=0;j<i;j++){
        const opts=links[best[i]].get(best[j])||[];for(const eq of opts){const child=cut(rays,eq);if(child)search(child);}
      }
    }
    search(Array.from({length:r},(_,i)=>Array.from({length:r},(_,j)=>+(i===j))));
  }
  function canonical(w){
    const s=w.join("");for(let k=0;k<size;k++)for(const step of [1,-1]){
      for(let i=0;i<size;i++){const x=w[(k+step*i+size)%size];if(x<w[i])return false;if(x>w[i])break;}
    }return true;
  }
  function generate(prefix,mask){
    if(prefix.length===size){
      if(mask!==allMask||!canonical(prefix))return;const rank=stat.words++;
      if(rank>=offset&&rank<offset+limit){stat.checked++;work(prefix);}return;
    }
    for(let v=0;v<r;v++){prefix.push(v);generate(prefix,mask|1<<v);prefix.pop();}
  }
  // The least actual gap has rank zero; choose its first position by a dihedral rotation.
  generate([0],1);
  return {r,stat,term:[...seenTerm.values()]};
}
function normalizedCircleCharts(rows){
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  function bez(a,b){if(!b)return [1,0];const [x,y]=bez(b,a%b);return [y,x-Math.floor(a/b)*y];}
  const mod=(x,h)=>(x%h+h)%h;
  const forms=new Map(),discrete=new Map();
  for(const row of rows){
    if(row.rays.length>2)throw Error("dimension");
    const pos=row.rays.map(ray=>{let s=0;return [0,...row.word.map(j=>(s+=ray.slice(0,j+1).reduce((a,b)=>a+b,0)))];});
    if(pos.length===1){const p=pos[0],N=p[8];if(N>18){const z=p.slice(0,8);let best=null;
      for(let k=1;k<N;k++)if(gcd(k,N)===1)for(const a of z){const v=z.map(x=>mod(k*(x-a),N)).sort((a,b)=>a-b);if(best===null||v.join(",")<best)best=v.join(",")}
      discrete.set(N+"|"+best,{N,pins:best.split(",").map(Number)});}continue;}
    const [A,B]=pos,a=A[8],b=B[8],h=gcd(a,b),m=a/h,n=b/h,[p,q]=bez(m,n);
    let sites=A.slice(0,8).map((v,i)=>[n*v-m*B[i],mod(p*v+q*B[i],h)]);
    const min=Math.min(...sites.map(x=>x[0]));sites=sites.map(([l,j])=>[l-min,j]);
    const g=sites.reduce((a,x)=>gcd(a,x[0]),0);sites=sites.map(([l,j])=>[l/g,j]);let best=null,cand,actualH;
    for(const d of [1,-1])for(const e of [1,-1])for(let v=0;v<h;v++)for(let w=0;w<h;w++){
      let z=sites.map(([l,j])=>[d*l,mod(e*j+v*l+w,h)]);
      const lo=Math.min(...z.map(x=>x[0]));z=z.map(([l,j])=>[l-lo,j]);
      const t=z.reduce((a,x)=>gcd(a,x[1]),h),h1=h/t;z=z.map(([l,j])=>[l,j/t]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
      const key=String(h1).padStart(3,"0")+"|"+z.map(u=>u.join(":")).join(",");
      if(best===null||key<best){best=key;cand=z;actualH=h1;}
    }
    if(!forms.has(best))forms.set(best,{h:actualH,sites:cand,classes:row.classes,occurs:0});forms.get(best).occurs++;
  }
  return {continuous:[...forms.values()],discrete:[...discrete.values()]};
}
function checkDiscreteCircle(N,base){
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  const prime=p=>p>1&&Array.from({length:Math.max(0,Math.floor(Math.sqrt(p))-1)},(_,i)=>i+2).every(i=>p%i);
  const out=[];
  for(const p of [41,61,191,229,281,401,419,571,601,761]){
    if((p-1)%N||!prime(p))continue;
    const pow=(a,k)=>{let x=1;for(;k;k>>=1,a=a*a%p)if(k&1)x=x*a%p;return x};
    const g=Array.from({length:p-2},(_,i)=>i+2).find(x=>pow(x,N)===1&&Array.from({length:N-1},(_,i)=>i+1).every(k=>pow(x,k)!==1));
    const H=Array.from({length:N},(_,i)=>[pow(g,i),pow(g,(N-i)%N)]);
    const mod=x=>(x%p+p)%p,dist=(a,b)=>mod((a[0]-b[0])*(a[1]-b[1]));
    const full=new Set(H.map(x=>dist(x,H[0])));if(full.size!==(N>>1)+1)throw Error("colliding chords");
    const grades=[];
    for(let k=1;k<N;k++)if(gcd(k,N)===1){
      const B=base.map(i=>H[i*k%N]),D=new Set();for(let i=0;i<8;i++)for(let j=0;j<i;j++)D.add(dist(B[i],B[j]));
      if(D.size!==8||D.has(0))throw Error("palette mismatch");
      const survivors=[];
      for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(B.every(pin=>D.has(dist([x,y],pin))))survivors.push([x,y]);
      const bad=survivors.filter(([x,y])=>x||y).filter(([x,y])=>!H.some(([a,b])=>x===a&&y===b));
      let nbad=0;
      function visit(rest,n,off){
        if(off)nbad=Math.max(nbad,n);
        for(let i=0;i<rest.length;i++){const q=rest[i];visit(rest.slice(i+1).filter(x=>D.has(dist(x,q))),n+1,off||bad.includes(q));}
      }
      if(bad.length)visit(survivors,0,false);
      grades.push({k,survivors:survivors.length,nonHost:bad.length,maximumExtrasWithNonhost:nbad});
    }
    out.push({N,base,p,g,grades});
    if(grades.every(x=>x.maximumExtrasWithNonhost<9))return out.at(-1);
  }
  throw Error("insufficient reduction");
}
const fs=require("node:fs"),path=require("node:path");
const lock=JSON.parse(fs.readFileSync(path.join(__dirname,"eight-angular-charts.json"),"utf8"));
let rows=[];const counts=[];
for(let r=1;r<=8;r++){
  const out=circularGapCensus(8,r);rows.push(...out.term);counts.push({r,...out.stat});
}
const shapes=normalizedCircleCharts(rows);
if(JSON.stringify(counts)!==JSON.stringify(lock.counts)||JSON.stringify(shapes)!==JSON.stringify(lock.shapes))throw Error("angular chart census mismatch");
const finite=shapes.discrete.map(t=>checkDiscreteCircle(t.N,t.pins));
if(JSON.stringify(finite)!==JSON.stringify(lock.exceptionalHosts))throw Error("exceptional hosts mismatch");
console.log(JSON.stringify({counts,terminal:rows.length,continuous:shapes.continuous.length,discreteBeyond18:shapes.discrete.length}));
for(const t of finite)console.log(JSON.stringify(t));
