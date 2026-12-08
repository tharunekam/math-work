"use strict";
"use strict";
function circularGapCensus(size,r,K,limit=Infinity,offset=0){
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
      if(forms.length<=K){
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
        while(pick.length<K+1){let m=-1,bestInc=Infinity;
          for(const x of order)if(!used.has(x)){const inc=pick.reduce((a,y)=>a+(links[x].get(y)?.length||0),0);if(inc<bestInc){bestInc=inc;m=x;if(!inc)break}}
          pick.push(m);used.add(m);score+=bestInc;
        }
        if(score<bestScore){best=pick;bestScore=score;}if(!score)break;
      }
      if(!bestScore){stat.empty++;return}stat.branches+=bestScore;
      for(let i=0;i<K+1;i++)for(let j=0;j<i;j++){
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
  const missing=Array.from({length:1<<r},(_,mask)=>{let n=r;for(let k=mask;k;k&=k-1)n--;return n;});
  function generate(prefix,mask){
    if(missing[mask]>size-prefix.length)return;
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

function normalizedCircleCharts(rows,size,regularThreshold){
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  function bez(a,b){if(!b)return [1,0];const [x,y]=bez(b,a%b);return [y,x-Math.floor(a/b)*y];}
  const mod=(x,h)=>(x%h+h)%h;
  const forms=new Map(),discrete=new Map();
  for(const row of rows){
    if(row.rays.length>2)throw Error("dimension");
    const pos=row.rays.map(ray=>{let s=0;return [0,...row.word.map(j=>(s+=ray.slice(0,j+1).reduce((a,b)=>a+b,0)))];});
    if(pos.length===1){const p=pos[0],N=p[size];if(N>regularThreshold){const z=p.slice(0,size);let best=null;
      for(let k=1;k<N;k++)if(gcd(k,N)===1)for(const a of z){const v=z.map(x=>mod(k*(x-a),N)).sort((a,b)=>a-b);if(best===null||v.join(",")<best)best=v.join(",")}
      discrete.set(N+"|"+best,{N,pins:best.split(",").map(Number)});}continue;}
    const [A,B]=pos,a=A[size],b=B[size],h=gcd(a,b),m=a/h,n=b/h,[p,q]=bez(m,n);
    let sites=A.slice(0,size).map((v,i)=>[n*v-m*B[i],mod(p*v+q*B[i],h)]);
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

const expected=require("./nine-angular-classification.json"),sets=[];
for(let r=1;r<=9;r++)sets.push(circularGapCensus(9,r,8));
const all=sets.flatMap(s=>s.term),result={counts:sets.map(s=>s.stat),shapes:normalizedCircleCharts(all,9,17)};
if(JSON.stringify(expected)!==JSON.stringify(result))throw Error("nine-pin angular census");
console.log(JSON.stringify(result));
