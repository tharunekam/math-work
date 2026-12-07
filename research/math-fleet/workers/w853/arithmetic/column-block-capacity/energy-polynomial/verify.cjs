'use strict';
function spectrum(n, E, method){
  const isSquare=method==='displacement', cap=isSquare?E:E/2;
  const bits=Array.from({length:n},(_,i)=>1n<<BigInt(i)), zero=()=>Array(cap+1).fill(0n);
  const initial=zero();initial[0]=1n;
  const ordinary=row=>(isSquare?row.filter((_,i)=>i%2===0):row).map(String);
  const all=[ordinary(initial)];let frontier=new Map([[0n,{ways:initial,least:0}]]),edges=0;
  const radius=Math.floor(Math.sqrt(E));
  for(let i=0;i<n;i++){
    const next=new Map(),bounds=new Map();
    function sortedCompletion(mask){
      if(bounds.has(mask))return bounds.get(mask);
      let pos=i+1,cost=0;
      for(let v=0;v<n;v++)if(!(mask&bits[v])){cost+=(v-pos)**2;pos++;}
      bounds.set(mask,cost);return cost;
    }
    for(const[used,row]of frontier){
      let smaller=0,sum=0;
      for(let v=isSquare?Math.max(0,i-radius):0;v<=(isSquare?Math.min(n-1,i+radius):n-1);v++){
        if(used&bits[v])continue;
        const step=isSquare?(i-v)**2:v*smaller-sum;
        sum+=v;smaller++;
        const least=row.least+step;if(least>cap){if(!isSquare)break;continue;}
        const mask=used|bits[v],top=isSquare?cap-sortedCompletion(mask):cap;
        if(least>top)continue;
        let child=next.get(mask);
        if(!child){child={ways:zero(),least};next.set(mask,child);}else child.least=Math.min(child.least,least);
        edges++;
        for(let j=row.least;j+step<=top;j++)if(row.ways[j])child.ways[j+step]+=row.ways[j];
      }
    }
    frontier=next;const row=next.get((1n<<BigInt(i+1))-1n).ways;
    if(isSquare&&row.some((v,j)=>j%2===1&&v!==0n))throw Error('odd displacement');
    all.push(ordinary(row));
  }
  return {all,edges};
}
function choose(n,k){if(k<0)return 0n;let v=1n;for(let i=0;i<k;i++)v=v*BigInt(n-i)/BigInt(i+1);return v;}
function polynomialAudit(a,cap){
  const zero=()=>Array(cap+1).fill(0n),ind=[zero()];
  function prod(out,l,r,sign){for(let i=0;i<=cap;i++)if(l[i])for(let j=0;i+j<=cap;j++)if(r[j])out[i+j]+=sign*l[i]*r[j];}
  for(let n=1;n<=cap+1;n++){const row=a[n].slice();for(let m=1;m<n;m++)prod(row,ind[m],a[n-m],-1n);
    if(row.some((v,e)=>v<0n||(v&&n>1&&(e<n-1||(e===n-1&&n!==2)))))throw Error('primitive span');ind.push(row);}
  for(let n=a.length;n<=2*cap;n++){const row=zero();for(let m=1;m<ind.length;m++)prod(row,ind[m],a[n-m],1n);a.push(row);}
  const checks=[];for(let e=1;e<=cap;e++){let v=Array.from({length:e+1},(_,i)=>a[e+i][e]),guess=0n;
    v.forEach((y,i)=>{guess+=(i%2?-1n:1n)*choose(e+1,i+1)*y;});
    const gap=guess-a[e-1][e];if(gap!==(e%2?-1n:1n))throw Error('boundary');
    let degree=null;if(e>=5){v=v.map((y,i)=>y-choose(i,e)-BigInt(2*(e-2))*choose(i+1,e-2)-BigInt(e-3)*choose(i+2,e-3)-BigInt(2*(e-4)**2)*choose(i+2,e-4));degree=-1;for(let k=0;v.length;k++){if(v.some(x=>x))degree=k;v=v.slice(1).map((x,i)=>x-v[i]);}if(degree>e-5)throw Error('degree');}
    checks.push([e,String(gap),degree]);}
  return {primitive:ind.map(r=>r.map(String)),checks};
}
function brute(n,cap){const counts=Array(cap+1).fill(0n),seq=[];
  function walk(mask,energy){if(seq.length===n){let high=-1;for(let i=0;i<n-1;i++){high=Math.max(high,seq[i]);if(high===i)return;}if(energy<=2*cap)counts[energy/2]++;return;}
    for(let v=0;v<n;v++)if(!(mask&(1<<v))){const e=energy+(seq.length-v)**2;seq.push(v);walk(mask|(1<<v),e);seq.pop();}}
  walk(0,0);return counts.map(String);}
function run(){
  const a=spectrum(101,200,'displacement'),b=spectrum(101,200,'inversions');
  if(JSON.stringify(a.all)!==JSON.stringify(b.all)||a.edges!==1179459||b.edges!==1179459)throw Error('independent spectra');
  const formal=polynomialAudit(a.all.map(row=>row.map(BigInt)),100);
  for(let n=1;n<=8;n++)if(JSON.stringify(brute(n,100))!==JSON.stringify(formal.primitive[n]))throw Error('primitive '+n);
  const sum32=a.all[31].slice(0,93).reduce((s,v)=>s+BigInt(v),0n);
  if(sum32!==1024748670143007842n||a.all[46][62]!=='398048303037292172602')throw Error('order controls');
  return{displacementEdges:a.edges,weightedInversionEdges:b.edges,order32Low:String(sum32),order47At124:a.all[46][62],all:a.all,...formal};
}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run()));
