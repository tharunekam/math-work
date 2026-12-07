function groupedOblongInventory(labels,broken=[]) {
  const raw=new Set(labels),except=new Set(broken),out=[];
  for(const k of labels.slice().sort((a,b)=>a-b)) {
    const pair=Math.ceil(k/2);
    if(raw.has(2*pair-1)&&raw.has(2*pair)&&!except.has(pair)){
      if(k%2)out.push([-pair,2*pair,4*pair]);
    }else out.push([k,k,k+1]);
  }
  return out.sort((a,b)=>b[1]*b[2]-a[1]*a[2]||a[0]-b[0]);
}
function expandGroupedOblongs(tiles) {
  return tiles.flatMap(([tag,x,y,w,h])=>{
    if(tag>0)return [[tag,x,y,w,h]];
    const k=-2*tag;
    return w>h?[[k-1,x,y,k-1,k],[k,x+k-1,y,k+1,k]]:[[k-1,x,y,k,k-1],[k,x,y+k-1,k,k+1]];
  });
}
function transverseTemplates(values,extent){
 const n=values.length, full=2**n-1, out=new Map(), path=[], seen=new Set([0]);
 function walk(mask,at){
   if(!mask){
     if(at!==0)return;
     let low=Math.min(...path.map(q=>q[1])),high=Math.max(...path.map(q=>q[2]));
     if(high-low>extent)return;let rows=path.map(([k,a,b])=>[k,a-low,b-low]).sort((u,v)=>v[0]-u[0]);
     const flip=rows.map(([k,a,b])=>[k,high-low-b,high-low-a]);
     const key=[JSON.stringify(rows),JSON.stringify(flip)].sort()[0];
     out.set(key,JSON.parse(key));return;
   }
   for(let j=0;j<n;j++)if(mask&(1<<j)){
     if(!path.length&&j)continue;
     for(const s of (!path.length?[1]:[-1,1])){
       const k=values[j],b=at+s*k,next=mask^(1<<j);
       if((next&&seen.has(b))||(!next&&b))continue;
       path.push([k,Math.min(at,b),Math.max(at,b)]);if(next)seen.add(b);
       walk(next,b);if(next)seen.delete(b);path.pop();
     }
   }
 }walk(full,0);return [...out.values()];
}
function cycleDomain(weights,templates,N){
 const expanded=[];for(const word of templates){
   const span=Math.max(...word.map(q=>q[2]));
   for(const reflected of [false,true])expanded.push({span:2*span,offsets:new Map(word.map(([k,a,b])=>[k,2*(reflected?span-b:a)]))});
 }
 const mask=(1n<<BigInt(expanded.length))-1n, anchors=new Map(), deltas=new Map();for(const k of weights)anchors.set(k,Array.from({length:N+1},()=>0n));
 for(let i=0;i<expanded.length;i++){const {span,offsets}=expanded[i],bit=1n<<BigInt(i);
   for(const [k,off]of offsets){const aa=anchors.get(k);for(let j=off;j<=N-span+off;j++)aa[j]|=bit;
     for(const [l,p]of offsets){const code=((k*32+l)*(2*N+1))+(p-off+N);deltas.set(code,(deltas.get(code)??0n)|bit);}
   }
 }
 function admit(points){let v=mask,first=null;
   for(const [k,axis,pos]of points){if(!anchors.has(k))continue;
    if(!first)first=[k,axis,pos];else if(first[1]!==axis)return false;
    v&=anchors.get(k)[pos];
    if(first[0]!==k){const key=(first[0]*32+k)*(2*N+1)+(pos-first[2]+N);v&=deltas.get(key)??0n;}
    if(!v)return false;
   }return true;
 }
 return admit;
}
function solveGroupedProfile(parts,side,options={}){
 const n=parts.length,full=2**n-1,N=side,sky=new Uint16Array(N),orient=parts.map(([k,a,b])=>[[a,b],[b,a]]);
 const sum=parts.reduce((q,[,a,b])=>q+a*b,0);if(sum!==N*N||n>28)throw Error("area/piece limit");
 const boundary=new Map(), fullEdge=(1n<<BigInt(N+1))-1n;
 function edge(mask){if(!mask)return 1n;if(boundary.has(mask))return boundary.get(mask);const bit=mask&-mask,i=31-Math.clz32(bit),p=edge(mask^bit);
  const [a,b]=orient[i][0];const v=(p|(p<<BigInt(a))|(p<<BigInt(b)))&fullEdge;boundary.set(mask,v);return v;
 }
 const seen=new Set(),stack=[],odd=[],stat={nodes:0,edges:0,projections:0,cacheHits:0,capped:false},budget=options.budget??1000000;
 const maxCache=options.cache??90000,shape=options.projection;
 function visit(mask){
  if(!mask)return stack.map(p=>p.slice());if(++stat.nodes>budget){stat.capped=true;return null;}
  const e=edge(mask),valleys=[];let minimum=N;
  for(let i=0;i<N;){let j=i+1;const y=sky[i];while(j<N&&sky[j]===y)j++;minimum=Math.min(minimum,y);if(y<N&&(i===0||sky[i-1]>y)&&(j===N||sky[j]>y)){
    if(!((e>>BigInt(j-i))&1n)){stat.edges++;return null;}
    valleys.push([i,y,j-i]);}i=j;}
  for(let m=mask;m;m&=m-1){const i=31-Math.clz32(m&-m);if(Math.min(...orient[i][0])>N-minimum)return null;}
  let moves=null;
  for(const [x,y,width]of valleys){let cand=[];
    for(let m=mask;m;m&=m-1){const bit=m&-m,i=31-Math.clz32(bit),[k]=parts[i];for(const [a,b]of orient[i]){
     if(a>width||y+b>N||(!stack.length&&a<b))continue;
     if(stack.length&&i<stack[0][5]&&(x===0||x+a===N)&&(y===0||y+b===N))continue;
     if(!((edge(mask^bit)>>BigInt(width-a))&1n))continue;
     const pt=a%2?[b/2,0,y]:b%2?[a/2,1,x]:null;
     if(pt&&shape&&!shape([...odd,pt])){stat.projections++;continue;}
     cand.push([k,x,y,a,b,i,pt]);}}
   if(!cand.length)return null;if(!moves||cand.length<moves.length)moves=cand;
  }
  if(!moves)throw Error("no valley");const key=mask+"|"+(stack[0]?.[5]??0)+"|"+String.fromCharCode(...sky);
  if(seen.has(key)){stat.cacheHits++;return null;}
  for(const move of moves){const [k,x,y,a,b,i,pt]=move;sky.fill(y+b,x,x+a);stack.push(move);if(pt)odd.push(pt);
    const res=visit(mask^(1<<i));if(pt)odd.pop();stack.pop();sky.fill(y,x,x+a);
    if(res||stat.capped)return res;}
  if(seen.size<maxCache)seen.add(key);return null;
 }
 const result=visit(full);return {...stat,solution:result?.map(v=>v.slice(0,5))??null};
}

const {readFileSync}=await import("node:fs");
const data=JSON.parse(readFileSync(new URL("signed-140-complement.json",import.meta.url),"utf8"));
const pieces=groupedOblongInventory(data.secondHint.map(row=>row[0]));
const groups=[[22,21,20,15,14,11,9],[22,21,15,14],[20,11,9]];
const patterns=groups.map(w=>transverseTemplates(w,70));
const allowed=groups.map((w,i)=>cycleDomain(w,patterns[i],140));
const control=solveGroupedProfile([[9,9,10],[7,7,8],[6,6,7],[5,5,6],[4,4,5],[3,3,4],[2,2,3]],16);
if(!control.solution)throw Error("positive control failed");
const projection=points=>allowed[0](points)||(allowed[1](points)&&allowed[2](points));
const filtered=solveGroupedProfile(pieces,140,{projection,budget:22000000});
const plain=solveGroupedProfile(pieces,140,{budget:35000000,cache:180000});
if(filtered.capped||plain.capped||filtered.solution||plain.solution)throw Error("classification changed");
console.log(JSON.stringify({patterns:patterns.map(p=>p.length),filtered,plain,control},null,2));
