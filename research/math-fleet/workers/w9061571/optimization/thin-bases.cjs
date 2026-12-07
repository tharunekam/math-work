"use strict";
const fs=require("node:fs"),crypto=require("node:crypto");
function greedyBases(ys) {
 const N=1000000,possible=new Set();const gcd=(a,b)=>{while(b){let r=a%b;a=b;b=r}return a};
 for(const y of ys){let ph=0;for(let i=0;i<y;i++)if(gcd(i,y)===1)ph++;
  for(let x=0;x**4+y*ph<=N;x++)possible.add(x**4+y*ph)}
 const bases=[...possible].sort((a,b)=>a-b),nB=bases.length;
 if(nB>=65536)throw Error("index width");
 const tri=[];for(let z=1;z*(z+1)/2<=N;z++)tri.push(z*(z+1)/2);
 const goal=new Uint8Array(N+1).fill(2);goal[0]=goal[1]=0;
 for(const n of [2,6,20,26,40,82,89,105,305,416,470,725,6135,25430,90285,3,5,480])goal[n]=1;
 const ends=new Uint32Array(N+2),score=new Uint16Array(nB);
 for(let i=0;i<nB;i++)for(const t of tri){const n=bases[i]+t;if(n>N)break;if(goal[n]){++ends[n+1];++score[i]}}
 for(let i=1;i<ends.length;i++)ends[i]+=ends[i-1];
 const adj=new Uint16Array(ends[N+1]),cursor=ends.slice();
 for(let i=0;i<nB;i++)for(const t of tri){const n=bases[i]+t;if(n>N)break;if(goal[n])adj[cursor[n]++]=i}
 const heads=new Int32Array(tri.length+1).fill(-1),prev=new Int32Array(nB).fill(-1),next=new Int32Array(nB).fill(-1),taken=new Uint8Array(nB);
 function add(i){const q=score[i],h=heads[q];prev[i]=-1;next[i]=h;if(h>=0)prev[h]=i;heads[q]=i}
 function del(i){const p=prev[i],n=next[i];if(p<0)heads[score[i]]=n;else next[p]=n;if(n>=0)prev[n]=p}
 for(let i=nB-1;i>=0;i--)add(i);
 let max=tri.length, remaining=goal.reduce((a,b)=>a+b,0),steps=0;
 const selected=[];
 while(remaining){while(max&&heads[max]<0)--max;if(!max)throw Error("uncovered "+remaining);
  const i=heads[max];del(i);taken[i]=1;selected.push(bases[i]);
  let contribution=0;for(const t of tri){const n=bases[i]+t;if(n>N)break;if(!goal[n])continue;
   goal[n]--;remaining--;contribution++;if(goal[n])continue;
   for(let j=ends[n];j<ends[n+1];j++){const k=adj[j];if(taken[k])continue;del(k);score[k]--;add(k);steps++}
  }
  if(contribution!==score[i])throw Error("incorrect score");
 }
 return {available:bases.length,selected,incidences:adj.length,updatedScores:steps};
}
function thinBases(ys, seed, keep) {
 const N=1000000;const gcd=(a,b)=>{while(b){const r=a%b;a=b;b=r}return a};
 const B=new Set();for(const y of ys){let phi=0;for(let j=0;j<y;j++)if(gcd(j,y)===1)phi++;
   for(let x=0;x**4+y*phi<=N;x++)B.add(x**4+y*phi)}
 const tri=[];for(let z=1;z*(z+1)/2<=N;z++)tri.push(z*(z+1)/2);
 const cnt=new Uint16Array(N+1),target=new Uint8Array(N+1).fill(2);target[0]=target[1]=0;
 for(const n of [2,6,20,26,40,82,89,105,305,416,470,725,6135,25430,90285,3,5,480])target[n]=1;
 for(const k of B)if(!keep.has(k))B.delete(k); const cands=[...B];for(const b of cands)for(const t of tri){const n=b+t;if(n>N)break;cnt[n]++}
 let state=seed||1;const rand=()=>{state^=state<<13;state^=state>>>17;state^=state<<5;return state>>>0};
 if(seed===0)cands.sort((a,b)=>b-a);else for(let i=cands.length-1;i>0;i--){let j=rand()%(i+1);[cands[i],cands[j]]=[cands[j],cands[i]]}
 for(const b of cands){
  let ok=true;for(const t of tri){const n=b+t;if(n>N)break;if(cnt[n]<=target[n]){ok=false;break}}
  if(!ok)continue;B.delete(b);for(const t of tri){const n=b+t;if(n>N)break;cnt[n]--}
 }
 for(let i=0;i<=N;i++)if(cnt[i]<target[i])throw Error("uncovered "+i);
 return [...B].sort((a,b)=>a-b);
}
function verifyBaseSubset(selected, subset) {
  function gcd(a,b){while(b){const d=a%b;a=b;b=d}return a}
  const N=1000000, a=new Uint8Array((N>>3)+1), seen=new Set(), ex=[2,6,20,26,40,82,89,105,305,416,470,725,6135,25430,90285];
  if(new Set(selected).size!==selected.length)throw Error("duplicate witness input");
  for(const y of selected) {
    if(!Number.isInteger(y)||y<1||y>2000)throw Error("bad y");
    let cop=0;for(let j=0;j<y;j++)if(gcd(j,y)===1)cop++;
    for(let x=0;x**4+y*cop<=N;x++){const k=x**4+y*cop;if(!subset.has(k))continue;seen.add(k);a[k>>3]|=1<<(k&7)}
  }
  if(seen.size!==subset.size)throw Error("claimed base lacks representation");let hex="";for(let i=a.length-1;i>=0;i--)hex+=a[i].toString(16).padStart(2,"0");
  const basis=BigInt("0x"+hex),full=(1n<<BigInt(N+1))-1n,requiredOne=full^3n;
  let requiredTwo=requiredOne;for(const n of [...ex,3,5,480])requiredTwo&=~(1n<<BigInt(n));
  let one=0n,two=0n,rows=0;
  for(let z=1;z*(z+1)/2<=N;z++){const v=(basis<<BigInt(z*(z+1)/2))&full;two|=one&v;one|=v;rows++}
  if((one&requiredOne)!==requiredOne||(two&requiredTwo)!==requiredTwo)throw Error("uncovered finite theorem");
  return {minimum_n:2,maximum_n:N,basis_population:seen.size,triangular_rows:rows,y_count:selected.length,
     independent_totients:"direct Euclidean gcd",one_site_gap_count:0,two_distinct_z_required_gap_count:0,
     singleton_exceptions:ex,same_z_separately_proved:[3,5,480]};
}
const witness=JSON.parse(fs.readFileSync(process.argv[2],"utf8")).witnesses;
const g=greedyBases(witness);
const ks=thinBases(witness,0,new Set(g.selected));
const verified=verifyBaseSubset(witness,new Set(ks));
const bitmap=Buffer.alloc(125001);
for(const k of ks)bitmap[k>>3]|=1<<(k&7);
const sha=crypto.createHash("sha256").update(bitmap).digest("hex");
if(sha!=="2db7b0066af0077245dc3ede4c7491072866968d02a5ced31376618476ad727f")throw Error("Basis digest mismatch");
console.log(JSON.stringify({available:g.available,greedy:g.selected.length,verified,basis_sha256:sha},null,2));
if(process.argv[3])fs.writeFileSync(process.argv[3],bitmap);
