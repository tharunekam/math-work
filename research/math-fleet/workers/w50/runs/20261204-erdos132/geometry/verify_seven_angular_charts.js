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
function sevenSmallHosts(census){
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),mod=(a,n)=>(a%n+n)%n;
  const hosts=new Map();
  function add(N,pins){
    const O=pins[0];pins=pins.map(x=>mod(x-O,N));const d=pins.reduce(gcd,N);
    N/=d;pins=pins.map(x=>x/d);if(new Set(pins).size!==7)return;
    let best=null;
    for(let k=1;k<N;k++)if(gcd(k,N)===1)for(const anchor of pins){
      const label=pins.map(x=>mod(k*(x-anchor),N)).sort((a,b)=>a-b).join(",");
      if(best===null||label<best)best=label;
    }
    hosts.set(N+"|"+best,{N,pins:best.split(",").map(Number)});
  }
  for(const h of census.discrete)add(h.N,h.pins);
  for(const F of census.continuous){
    const {h,sites}=F,L=Math.max(...sites.map(t=>t[0]));
    for(let j=1;j<=2*L;j++){
      const N=j*h;
      for(let a=0;a<N;a++)add(N,sites.map(([l,b])=>mod(l*a+j*b,N)));
    }
  }
  return [...hosts.values()].sort((a,b)=>a.N-b.N||a.pins.join(",").localeCompare(b.pins.join(",")));
}
function sevenRegularBank(N,pins,primes,target=9) {
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  const prime=p=>p>1&&Array.from({length:Math.max(0,Math.floor(Math.sqrt(p))-1)},(_,i)=>i+2).every(i=>p%i);
  const modN=x=>(x%N+N)%N,steps=new Set();
  for(let i=0;i<7;i++)for(let j=0;j<i;j++){let d=modN(pins[i]-pins[j]);steps.add(Math.min(d,N-d));}
  const q=steps.size;
  if(q<7)return {N,pins,q,eligible:false};
  const checks=[];
  for(const p of primes){
    if((p-1)%N||!prime(p))continue;
    const pow=(a,k)=>{let x=1;for(;k;k>>=1,a=a*a%p)if(k&1)x=x*a%p;return x};
    const g=Array.from({length:p-2},(_,i)=>i+2).find(x=>pow(x,N)===1&&Array.from({length:N-1},(_,i)=>i+1).every(k=>pow(x,k)!==1));
    const H=Array.from({length:N},(_,i)=>[pow(g,i),pow(g,(N-i)%N)]);
    const mod=x=>(x%p+p)%p,dist=(a,b)=>mod((a[0]-b[0])*(a[1]-b[1]));
    const oldAll=new Set(H.map(h=>dist(H[0],h)));if(oldAll.size!==(N>>1)+1)throw Error("host collision");
    const residues=new Set(H.map(([a,b])=>a*p+b)),verified=[];
    for(let k=1;k<=N/2;k++)if(gcd(k,N)===1){
      const B=pins.map(i=>H[i*k%N]),D=new Set();for(let i=0;i<7;i++)for(let j=0;j<i;j++)D.add(dist(B[i],B[j]));
      if(D.size!==q||D.has(0))throw Error("bad reduction");
      const hits=new Map(),base=[];
      for(let x=0;x<p;x++)for(let y=0;y<p;y++){
        if(residues.has(x*p+y)||x+y===0)continue; // at most one other site can be the center
        let fresh=-1,old=0,ok=true;
        for(const pin of B){const v=dist([x,y],pin);if(D.has(v)){old++;continue}
          if(q===8||fresh>=0&&v!==fresh){ok=false;break}fresh=v;}
        if(!ok||old<7-2*(8-q))continue;
        if(fresh<0)base.push([x,y]);else{if(!hits.has(fresh))hits.set(fresh,[]);hits.get(fresh).push([x,y]);}
      }
      let max=0;
      const palettes=q===8?[-1]:Array.from({length:p},(_,i)=>i);
      for(const fresh of palettes){
        const available=[...base,...(hits.get(fresh)||[])];
        if(available.length<=max)continue;
        function visit(remain,used){
          max=Math.max(max,used);if(max>=target)return;
          for(let i=0;i<remain.length&&used+remain.length-i>max&&max<target;i++){
            const a=remain[i],tail=remain.slice(i+1).filter(b=>{const d=dist(a,b);return D.has(d)||d===fresh});
            visit(tail,used+1);
          }
        }
        visit(available,0);
      }
      verified.push({unit:k,maximum:max});
    }
    checks.push({p,g,verified});
    if(verified.every(row=>row.maximum<target))return {N,pins,q,eligible:true,closed:true,last:checks.at(-1)};
  }
  return {N,pins,q,eligible:true,closed:false,checks};
}
function projectedSevenSix(N,pins){
 function gcd(a,b){return b?gcd(b,a%b):Math.abs(a)}
 const phi=Array.from({length:N},(_,i)=>i+1).filter(i=>gcd(i,N)===1).length;
 const exp=8*phi+2,F=1n<<BigInt(exp);let odd=N;while(!(odd%2))odd/=2;
 function power(a,j,p){let x=1n;for(;j;j>>=1n,a=a*a%p)if(j&1n)x=x*a%p;return x}
 let p,k,w,g,H;
 outer:for(k=BigInt(odd);k<F;k+=BigInt(2*odd)){
   p=k*F+1n;
   for(w=2n;w<=20n;w++)if(power(w,(p-1n)/2n,p)===p-1n){
     for(let b=2n;;b++){g=power(b,(p-1n)/BigInt(N),p);H=Array.from({length:N},(_,i)=>power(g,BigInt(i),p));if(new Set(H).size===N&&power(g,BigInt(N),p)===1n)break;}
     break outer;
   }
 }
 if(!H||p<=256n**BigInt(phi))throw Error("invalid prime");
 const mod=x=>(x%p+p)%p,host=H.map((t,i)=>[t,H[(N-i)%N]]),d=(a,b)=>mod((a[0]-b[0])*(a[1]-b[1]));
 const full=new Set(host.map(x=>d(x,host[0])));if(full.size!==1+(N>>1))throw Error("chord residues");
 const word=([x,y])=>x+","+y,forbidden=new Set(host.map(word));forbidden.add("0,0");
 const grades=[];
 for(let u=1;u<=N/2;u++)if(gcd(u,N)===1){
   const B=pins.map(i=>host[i*u%N]),old=[];
   for(let i=0;i<7;i++)for(let j=0;j<i;j++){const v=d(B[i],B[j]);if(!old.includes(v))old.push(v);}
   if(old.length!==6||old.includes(0n))throw Error("expected six chords");
   const bank=new Map();
   for(let a=0;a<7;a++)for(let b=a+1;b<7;b++)for(let c=b+1;c<7;c++){
     const T=B[b][1]-B[a][1],U=B[b][0]-B[a][0],V=B[c][1]-B[a][1],W=B[c][0]-B[a][0];
     const D=mod(T*W-U*V);if(!D)throw Error("singular triple");
     const E=power(D,p-2n,p);
     for(const A of old)for(const C of old)for(const G of old){
       const e=A-C,f=A-G;
       const point=[mod((e*W-U*f)*E),mod((T*f-e*V)*E)],key=word(point);
       if(forbidden.has(key)||bank.has(key)||d(point,B[a])!==A)continue;
       const colors=[...new Set(B.map(x=>d(point,x)).filter(t=>!old.includes(t)))];
       if(colors.length<=2)bank.set(key,{point,colors});
     }
   }
   const sites=[...bank.values()];let max=0,nodes=0;
   function expand(chosen,next,used){
     nodes++;max=Math.max(max,chosen.length);
     for(let i=0;i<next.length&&chosen.length+next.length-i>max&&max<target;i++){
       const x=next[i],needed=[...used,...x.colors];for(const y of chosen){const a=d(x.point,y.point);if(!old.includes(a))needed.push(a)}
       const colors=[...new Set(needed)];if(colors.length<=2)expand([...chosen,x],next.slice(i+1),colors);
     }
   }
   expand([],sites,[]);grades.push({unit:u,individuallyPossible:sites.length,maximum:max,nodes});
 }
 return {N,pins,p:String(p),k:String(k),w:String(w),g:String(g),phi,exp,grades};
}
module.exports={circularGapCensus,normalizedCircleCharts,sevenSmallHosts,sevenRegularBank};
if(require.main===module){
const fs=require("node:fs"),path=require("node:path");
const lock=JSON.parse(fs.readFileSync(path.join(__dirname,"seven-angular-charts.json"),"utf8"));
const counts=[],rows=[];
for(let r=1;r<=7;r++){const a=circularGapCensus(7,r,8);counts.push(a.stat);rows.push(...a.term);}
const charts=normalizedCircleCharts(rows,7,0),all=sevenSmallHosts(charts);
if(JSON.stringify(counts)!==JSON.stringify(lock.counts)||JSON.stringify(charts)!==JSON.stringify(lock.charts))throw Error("angular coverage");
const primes=Array.from({length:400},(_,i)=>i+3);let high=0,six=0,low=0;
for(const {N,pins} of all){
  const z=sevenRegularBank(N,pins,primes);
  if(z.eligible){if(!z.closed)throw Error("uncovered host");high++;}
  else if(z.q===6){const y=projectedSevenSix(N,pins);if(y.grades.some(x=>x.maximum>4))throw Error("six-chord extension");six++;}
  else {low++;continue;}
}
if(all.length!==380||high!==328||six!==40||low!==12)throw Error("host totals");
console.log(JSON.stringify({counts,terminal:rows.length,models:charts.continuous.length,isolated:charts.discrete.length,high,six,low}));
}
