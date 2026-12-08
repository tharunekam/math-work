"use strict";

function relaxedCover(word, caps, denominator=1000) {
  const left = Array.from({length:45},(_,i)=>Math.floor(word/2**i)%2===1);
  const blocked=new Set(),forbidden=[];
  for(let a=0;a<90;a++) for(let step=1;a+3*step<90;step++){
    const progression=[a,a+step,a+2*step,a+3*step];
    if(progression.some(x=>x<45 && !left[x]))continue;
    const right=progression.filter(x=>x>=45).map(x=>x-45);
    if(right.length===0)throw Error("left not free");
    if(right.length===1)blocked.add(right[0]);
    else forbidden.push({p:right,b:right.length-1,kind:"progression",a,step});
  }
  const sites=Array.from({length:45},(_,i)=>i).filter(i=>!blocked.has(i));
  const indices=new Map(sites.map((v,i)=>[v,i]));
  const rows=[],unique=new Set();
  function add(p,b,source){
    if(!p.length||p.length<=b && source.kind!=="unit")return;
    const key=p.join(",")+"/"+b;
    if(unique.has(key))return;
    unique.add(key);rows.push({p,b,...source});
  }
  for(const p of sites)add([p],1,{kind:"unit"});
  for(const h of forbidden){
    if(h.p.some(v=>blocked.has(v)))continue;
    add(h.p,h.b,{kind:h.kind,a:h.a,step:h.step});
  }
  const strongest=new Map();
  for(let step=1;step<=29;step++)for(let a=0;a<90;a++){
    let leftCount=0;const right=[];
    for(let len=1;len<=45;len++){
      const x=a+(len-1)*step;
      if(x>=90)break;
      if(x<45){if(left[x])leftCount++;continue;}
      if(indices.has(x-45))right.push(x-45);
      if(len<4||!right.length)continue;
      const bound=caps[len]-leftCount;
      if(bound<0)throw Error("invalid physical cap");
      if(bound>=right.length)continue;
      const key=right.join(","),old=strongest.get(key);
      if(!old||bound<old.b)strongest.set(key,{right:[...right],b:bound,a,step,len});
    }
  }
  for(const t of strongest.values())add(t.right,t.b,{kind:"dilated-window",a:t.a,step:t.step,len:t.len});
  const m=rows.length,n=sites.length,B=Array.from({length:m},(_,i)=>n+i),N=Array.from({length:n},(_,i)=>i);
  const D=Array.from({length:m+1},()=>new Float64Array(n+1));
  for(let i=0;i<m;i++){for(const p of rows[i].p)D[i][indices.get(p)]=1;D[i][n]=rows[i].b;}
  for(let j=0;j<n;j++)D[m][j]=-1;
  let pivots=0;
  while(true){
    let s=-1;
    for(let j=0;j<n;j++)if(D[m][j]<-1e-8 && (s<0||D[m][j]<D[m][s]-1e-8||Math.abs(D[m][j]-D[m][s])<1e-8&&N[j]<N[s]))s=j;
    if(s<0)break;
    let r=-1,limit=Infinity;
    for(let i=0;i<m;i++)if(D[i][s]>1e-8){
      const t=D[i][n]/D[i][s];
      if(t<limit-1e-8 || Math.abs(t-limit)<1e-8 && (r<0||B[i]<B[r])){r=i;limit=t;}
    }
    if(r<0)throw Error("unbounded");
    if(++pivots>10000)throw Error("pivot limit");
    const inv=1/D[r][s];
    for(let i=0;i<=m;i++)if(i!==r && Math.abs(D[i][s])>1e-14){
      const k=D[i][s]*inv;
      for(let j=0;j<=n;j++)if(j!==s)D[i][j]-=k*D[r][j];
      D[i][s]=-k;
    }
    for(let j=0;j<=n;j++)if(j!==s)D[r][j]*=inv;D[r][s]=inv;
    [B[r],N[s]]=[N[s],B[r]];
  }
  const weights=new Int32Array(m);
  for(let j=0;j<n;j++)if(N[j]>=n)weights[N[j]-n]=Math.max(0,Math.ceil(denominator*D[m][j]-1e-7));
  const covers=Object.fromEntries(sites.map(x=>[x,0]));
  for(let i=0;i<m;i++)if(weights[i])for(const p of rows[i].p)covers[p]+=weights[i];
  for(let j=0;j<n;j++)if(covers[sites[j]]<denominator){
    const d=denominator-covers[sites[j]];weights[j]+=d;covers[sites[j]]+=d;
  }
  const exact=rows.reduce((v,row,i)=>v+weights[i]*row.b,0);
  return {word,denominator,numerator:exact,bound:Math.floor(exact/denominator),
    blocked:[...blocked].sort((a,b)=>a-b),constraints:m,pivots,
    rows:rows.flatMap((row,i)=>weights[i]?[{...row,w:weights[i]}]:[])};
}

function verifyCover(cert,caps) {
 const chosen=new Set(Array.from({length:45},(_,i)=>i).filter(i=>Math.floor(cert.word/2**i)%2));
 if(chosen.size!==23)throw Error("unexpected left rank");
 for(const a of chosen)for(let d=1;a+3*d<45;d++)if([a+d,a+2*d,a+3*d].every(j=>chosen.has(j)))throw Error("left AP");
 const forbids=new Set();
 for(const a of chosen)for(let d=1;a+3*d<90;d++)if(a+3*d>=45&&chosen.has(a+d)&&chosen.has(a+2*d))forbids.add(a+3*d-45);
 if([...forbids].sort((a,b)=>a-b).join(",")!==cert.blocked.join(","))throw Error("forced right positions differ");
 const cover=new Int32Array(45),transcript=[];let cost=0;
 for(const row of cert.rows){
   if(!Number.isSafeInteger(row.w)||row.w<1)throw Error("noninteger certificate");
   let right,b,tag;
   if(row.kind==="unit"){right=row.p;b=1;tag=[0,row.p[0],row.w];if(right.length!==1||right[0]<0||right[0]>=45)throw Error("unit");}
   else{
     const n=row.kind==="progression"?4:row.len;
     if(!Number.isInteger(n)||n<1||n>45||row.step<1||row.a<0||row.a+(n-1)*row.step>=90)throw Error("invalid progression");
     const pos=Array.from({length:n},(_,j)=>row.a+j*row.step);
     const left=pos.filter(x=>x<45&&chosen.has(x)).length;
     right=pos.filter(x=>x>=45&&!forbids.has(x-45)).map(x=>x-45);
     b=caps[n]-left;
     if(row.kind==="progression"&&pos.some(x=>x<45&&!chosen.has(x)))throw Error("physical exclusion lacks left hypothesis");
     tag=[1,row.a,row.step,n,row.w];
   }
   if(b!==row.b||right.join(",")!==row.p.join(","))throw Error("row is not a proved bound");
   for(const i of right)cover[i]+=row.w;
   cost+=row.w*b;transcript.push(tag);
 }
 for(let i=0;i<45;i++)if(!forbids.has(i)&&cover[i]<cert.denominator)throw Error("uncovered coefficient");
 if(cert.numerator!==cost||cert.bound!==Math.floor(cost/cert.denominator))throw Error("global cover sum");
 return [cert.word,cert.numerator,transcript];
}

module.exports={relaxedCover,verifyCover};
