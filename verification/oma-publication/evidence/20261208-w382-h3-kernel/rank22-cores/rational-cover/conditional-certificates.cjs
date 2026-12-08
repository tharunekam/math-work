function conditionalCover(word,caps,yes=[],no=[],denominator=1000,maximumWindow=45) {
  const forced=new Set();
  for(let i=0;i<45;i++)if(Math.floor(word/2**i)%2)forced.add(i);
  const fixed=new Set(yes), negative=new Set(no);
  for(const i of fixed){if(negative.has(i))throw Error("contradictory branch");forced.add(45+i);}
  const blocked=new Set(negative),forbidden=[];
  function closed(reason){return {word,yes,no,closed:true,reason,bound:0,primal:[]};}
  for(let a=0;a<90;a++)for(let step=1;a+3*step<90;step++){
    const ap=[a,a+step,a+2*step,a+3*step];
    const missing=ap.filter(x=>!forced.has(x));
    if(!missing.length)return closed({kind:"progression",a,step});
    if(missing.some(x=>x<45))continue;
    const right=missing.map(x=>x-45);
    if(right.some(x=>negative.has(x)))continue;
    if(right.length===1)blocked.add(right[0]);
    else forbidden.push({p:right,b:right.length-1,kind:"progression",a,step});
  }
  const sites=Array.from({length:45},(_,i)=>i).filter(i=>!blocked.has(i)&&!fixed.has(i));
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
    for(let len=1;len<=maximumWindow;len++){
      const x=a+(len-1)*step;
      if(x>=90)break;
      if(forced.has(x))leftCount++;
      if(x<45)continue;
      if(indices.has(x-45))right.push(x-45);
      if(len<4||!right.length)continue;
      const bound=caps[len]-leftCount;
      if(bound<0)return closed({kind:"dilated-window",a,step,len});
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
  const primal=Array(n).fill(0);for(let i=0;i<m;i++)if(B[i]<n)primal[B[i]]=D[i][n];
  return {word,yes,no,primal:sites.map((x,i)=>[x,primal[i]]),denominator,numerator:exact,bound:fixed.size+Math.floor(exact/denominator),
    blocked:[...blocked].sort((a,b)=>a-b),constraints:m,pivots,
    rows:rows.flatMap((row,i)=>weights[i]?[{...row,w:weights[i]}]:[])};
}

function solveWord(word, caps, limit=400, target=17, maximumWindow=45) {
 const full=[];let maxDepth=0;
 function visit(yes,no){
  if(full.length>=limit)throw Error("search node limit");
  const row=conditionalCover(word,caps,yes,no,1000,maximumWindow);
  const depth=yes.length+no.length;maxDepth=Math.max(depth,maxDepth);
  const pos=full.length;
  const rec={yes:[...yes],no:[...no],bound:row.bound};full.push(rec);
  if(row.closed){rec.closed=row.reason;return pos;}
  if(row.bound<=target){rec.cert=row;return pos;}
  const candidates=row.primal.filter(([s,x])=>x>1e-7&&x<1-1e-7)
       .sort((a,b)=>Math.abs(a[1]-.5)-Math.abs(b[1]-.5)||a[0]-b[0]);
  if(!candidates.length)throw Error("integral uncapped assignment at "+word);
  const point=candidates[0][0];
  rec.point=point;
  rec.nonmember=visit(yes,no.concat(point));
  rec.member=visit(yes.concat(point),no);
  return pos;
 }
 visit([],[]);return {word,full,maxDepth};
}

function verifyConditionalTree(search,caps,rank=23,target=17,maximumWindow=45) {
 const all=search.full,word=search.word;
 const left=new Set(Array.from({length:45},(_,i)=>i).filter(i=>Math.floor(word/2**i)%2));
 if(left.size!==rank)throw Error("rank");
 for(const a of left)for(let d=1;a+3*d<45;d++)if([1,2,3].every(j=>left.has(a+j*d)))throw Error("left AP");
 const reached=new Set(),D=1000;
 function branch(pos,yes,no){
  if(reached.has(pos)||!all[pos])throw Error("unreachable or repeated branch");reached.add(pos);
  const entry=all[pos];
  if(entry.yes.join(",")!==yes.join(",")||entry.no.join(",")!==no.join(","))throw Error("branch condition");
  const plus=new Set([...left,...yes.map(x=>45+x)]),minus=new Set(no.map(x=>45+x));
  if(plus.size!==left.size+yes.length||minus.size!==no.length||yes.some(x=>minus.has(45+x)))throw Error("non-disjoint branch");
  const validPoint=x=>Number.isInteger(x)&&x>=0&&x<45;
  if(!yes.every(validPoint)||!no.every(validPoint))throw Error("right site");
  if(entry.point!==undefined){
    if(!validPoint(entry.point)||yes.includes(entry.point)||no.includes(entry.point))throw Error("reused pivot");
    return [1,entry.point,branch(entry.nonmember,yes,no.concat(entry.point)),branch(entry.member,yes.concat(entry.point),no)];
  }
  if(entry.closed){
   const row=entry.closed,n=row.kind==="progression"?4:row.len;
   const positions=Array.from({length:n},(_,k)=>row.a+k*row.step);
   if(row.step<=0||row.a<0||positions.at(-1)>=90||n<1||n>maximumWindow||positions.filter(x=>plus.has(x)).length<=caps[n])throw Error("invalid conflict");
   return [2,row.a,row.step,n];
  }
  const cert=entry.cert;if(!cert||cert.denominator!==D)throw Error("missing terminal proof");
  const blocked=new Set(minus);
  // Enumerate every triple of known selected physical points and complete its four AP roles.
  for(let a=0;a<90;a++)for(let step=1;a+3*step<90;step++){
   const progression=[a,a+step,a+2*step,a+3*step];
   const omitted=progression.filter(x=>!plus.has(x));
   if(!omitted.length)throw Error("expected a conflict certificate");
   if(omitted.length===1&&omitted[0]>=45)blocked.add(omitted[0]);
  }
  const live=new Set(Array.from({length:45},(_,i)=>i+45).filter(x=>!plus.has(x)&&!blocked.has(x)));
  const cover=new Uint32Array(90),receipt=[];let total=0;
  for(const row of cert.rows){
   const w=row.w;
   if(!Number.isSafeInteger(w)||w<1||w>100000)throw Error("integer weight");
   let supported,b,tag;
   if(row.kind==="unit"){
     const site=row.p[0]+45;if(row.p.length!==1||!live.has(site))throw Error("unit point");
     supported=[site];b=1;tag=[0,site-45,w];
   }else{
     const n=row.kind==="progression"?4:row.len;
     const positions=Array.from({length:n},(_,k)=>row.a+k*row.step);
     if(row.step<1||row.a<0||positions.at(-1)>=90||n<1||n>maximumWindow)throw Error("window");
     supported=positions.filter(x=>live.has(x));
     b=caps[n]-positions.filter(x=>plus.has(x)).length;
     tag=[1,row.a,row.step,n,w];
   }
   if(b<0||row.b!==b||row.p.join(",")!==supported.map(x=>x-45).join(","))throw Error("affine capacity row");
   for(const x of supported)cover[x]+=w;total+=b*w;receipt.push(tag);
  }
  if([...live].some(x=>cover[x]<D)||cert.numerator!==total||entry.bound!==yes.length+Math.floor(total/D)||entry.bound>target)throw Error("terminal does not prove requested bound");
  return [0,total,receipt];
 }
 const compact=branch(0,[],[]);
 if(reached.size!==all.length)throw Error("extraneous unreachable branch");
 return [word,compact];
}
module.exports={conditionalCover,solveWord,verifyConditionalTree};
