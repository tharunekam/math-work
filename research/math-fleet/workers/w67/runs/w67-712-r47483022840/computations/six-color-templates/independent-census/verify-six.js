"use strict";

// Independent enumeration. Fix the ordinary distinct-triple hypergraph
// first, then use Bron-Kerbosch on a graph whose vertices are ordered arcs.
// The primary enumeration runs in the opposite order and uses transversals.
function independent(n, listed) {
  const ids=Array.from({length:n},(_,i)=>i),M=[],D=[],words=[],Q0=[];
  for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++)if(i!==k)words.push([i,j,k]);
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j)D.push([i,j]);
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)M.push([i,j,k]);
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)for(let l=k+1;l<n;l++)Q0.push([i,j,k,l]);
  function permutations(xs){const arr=xs.slice(),ret=[];do{ret.push(arr.slice());
    let h=arr.length-2;while(h>=0&&arr[h]>=arr[h+1])h--;if(h<0)break;
    let j=arr.length-1;while(arr[j]<=arr[h])j--;[arr[h],arr[j]]=[arr[j],arr[h]];
    for(let i=h+1,k=arr.length-1;i<k;i++,k--)[arr[i],arr[k]]=[arr[k],arr[i]];
  }while(true);return ret;}
  const ps=permutations(ids),num=ps.length,all=(1<<D.length)-1;
  const low=x=>31-Math.clz32(x&-x),pop=x=>{x-=x>>>1&1431655765;
    x=(x&858993459)+(x>>>2&858993459);return ((x+(x>>>4)&252645135)*16843009)>>>24;};
  const four=Q0.map(q=>q.reduce((m,_,i)=>m|1<<M.findIndex(t=>t.join()===q.filter((_,j)=>i!==j).join()),0));
  const mi=new Map(M.map((t,i)=>[t.join(),i])), di=new Map(D.map((t,i)=>[t.join(),i]));
  const wi=new Map(words.map((t,i)=>[t.join(),i]));
  const sorted=t=>t.sort((a,b)=>a-b).join();
  const dm=ps.map(p=>D.map(([a,b])=>1<<di.get([p[a],p[b]].join())));
  const tm=ps.map(p=>M.map(t=>1<<mi.get(sorted(t.map(i=>p[i])))));
  const wm=ps.map(p=>words.map(t=>2**wi.get(sorted(t.map(i=>p[i])))));
  function table(moves,l){const T=new Float64Array(num*1024);
    for(let p=0;p<num;p++)for(let a=1;a<1024;a++)T[p*1024+a]=T[p*1024+(a&(a-1))]+(moves[p][l+low(a)]||0);
    return T;}
  const wt=Array.from({length:Math.ceil(words.length/10)},(_,p)=>table(wm,10*p));
  const st=[table(tm,0),table(tm,10)],visited=new Uint8Array(1<<M.length),match=new Set();
  const arcbit=(a,b)=>1<<di.get([a,b].join()),arcW=D.map(([a,b])=>2**wi.get(sorted([a,a,b])));
  const triW=M.map(t=>2**wi.get(t.join()));
  const fan=M.map(([a,b,c])=>[arcbit(a,b)|arcbit(a,c),arcbit(b,a)|arcbit(b,c),arcbit(c,a)|arcbit(c,b)]);
  let ordinaryLabelled=0,ordinaryOrbits=0,total=0,nReps=0,mis=0;
  const byOrdinarySize={};
  function checkOrbit(mask,size){
    if(!listed)return;
    const parts=[];let r=mask;for(const T of wt){parts.push(r%1024);r=Math.floor(r/1024);}
    let target=null,aut=0;
    for(let p=0;p<num;p++){
      let v=0;for(let j=0;j<parts.length;j++)v+=wt[j][p*1024+parts[j]];
      if(v===mask)aut++;if(listed.has(v)){if(target!==null&&target!==v)throw Error("duplicate primary orbit");target=v;}
    }
    if(target===null||num/aut!==size||listed.get(target)!==size||match.has(target))throw Error("orbit mismatch:"+mask);
    match.add(target);
  }
  for(let H=0;H<1<<M.length;H++){
    if(visited[H]||four.some(q=>(H&q)===q))continue;
    const autos=[];for(let p=0;p<num;p++){const v=st[0][p*1024+(H&1023)]+st[1][p*1024+(H>>>10)];
      visited[v]=1;if(v===H)autos.push(p);}
    ordinaryLabelled+=num/autos.length;ordinaryOrbits++;
    const G=D.map(([a,b],i)=>all^(1<<i)^arcbit(b,a));
    const needed=[];let base=0;
    for(let i=0;i<M.length;i++){
      if(H&(1<<i)){
        base+=triW[i];for(const f of fan[i]){const x=low(f),y=low(f^(1<<x));G[x]&=~(1<<y);G[y]&=~(1<<x);}
      }else if(!four.some(q=>((H|1<<i)&q)===q))needed.push(fan[i]);
    }
    let owned=0,orbitSum=0;
    function record(R){
      mis++;if(needed.some(row=>!row.some(f=>(R&f)===f)))return;
      owned++;let aut=1;
      for(let j=1;j<autos.length;j++){let s=R,v=0;while(s){v|=dm[autos[j]][low(s)];s&=s-1;}
        if(v<R)return;if(v===R)aut++;}
      orbitSum+=autos.length/aut;
      const size=num/aut;const k=pop(H);byOrdinarySize[k]=(byOrdinarySize[k]||0)+1;
      let s=R,mask=base;while(s){mask+=arcW[low(s)];s&=s-1;}
      checkOrbit(mask,size);total+=size;nReps++;
    }
    function bk(R,P,X){
      if(!P){if(!X)record(R);return;}
      let piv=0,best=-1;for(let s=P|X;s;s&=s-1){const k=low(s),count=pop(P&G[k]);if(count>best){best=count;piv=k;}}
      for(let candidates=P&~G[piv];candidates;candidates&=candidates-1){
        const k=low(candidates),b=1<<k;bk(R|b,P&G[k],X&G[k]);P&=~b;X|=b;}
    }
    bk(0,all,0);
    if(owned!==orbitSum)throw Error("arc orbit mismatch at "+H);
  }
  if(listed&&listed.size!==match.size)throw Error("omitted a primary representative");
  return {ordinaryLabelled,ordinaryOrbits,arc_maximal_independent_sets_examined:mis,
    labelled:total,representatives:nReps,reconciled_all_permutations:match.size,by_ordinary_edge_count:byOrdinarySize};
}
const fs=require("node:fs"),crypto=require("node:crypto");
const path=process.argv[2]||"six-colour-maximal-representatives.tsv";
const data=fs.readFileSync(path),hash=crypto.createHash("sha256").update(data).digest("hex");
if(hash!=="13fc337400495453a09b9f89a95a900b6243f9bce33ed43cd9f1a12a83f17f20")throw Error("incorrect source TSV: "+hash);
const lines=data.toString("ascii").trimEnd().split("\n");
if(lines.shift()!=="mask\tlabelled_multiplicity")throw Error("wrong header");
const rows=new Map();let last=-1;
for(const l of lines){const [m,w]=l.split("\t").map(Number);
 if(!Number.isSafeInteger(m)||m<=last||!Number.isInteger(w)||w<=0||720%w)throw Error("invalid row");
 rows.set(m,w);last=m;}
console.log(JSON.stringify({sha256:hash,...independent(6,rows)},null,2));
