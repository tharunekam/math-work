/* Algebraic exceptional disjoint progressions with exactly four pin colours.
   In each frame, compute every perpendicular bisector shared by two disjoint pairs,
   then specialize an observer varying on that line. Integer coordinates use diagonal
   metric (1,S); the distances from the specialized observer have denominator d². */
'use strict';
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){const z=a%b;a=b;b=z;}return a;}
function norm(v){let g=v.reduce((d,x)=>gcd(d,x),0);if(v.find(x=>x)<0)g=-g;return v.map(x=>x/g);}
function frame(hx,H){const S=4*H-hx*hx;return {P:[[-2,0],[0,0],[2,0],[hx-2,1],[hx,1],[hx+2,1]],S};}
function axes(P,S){
 const m=new Map(),n=P.map(([x,y])=>x*x+S*y*y);
 for(let j=0;j<P.length;j++)for(let i=0;i<j;i++){
  const eq=norm([2*(P[j][0]-P[i][0]),2*S*(P[j][1]-P[i][1]),n[j]-n[i]]);
  const key=eq.join(',');if(!m.has(key))m.set(key,{eq,pairs:[]});m.get(key).pairs.push([i,j]);
 }
 return [...m.values()].filter(x=>x.pairs.length>=2);
}
function probe(P,S,eq,parameter){
 const [a,b,c]=eq;let d,p,q;
 if(a){d=a;p=c-b*parameter;q=a*parameter;}else{d=b;p=b*parameter;q=c;}
 const g=gcd(gcd(d,p),q);d/=g;p/=g;q/=g;
 const old=[...new Set(P.flatMap(([x,y],i)=>P.slice(0,i).map(([v,w])=>((x-v)**2+S*(y-w)**2)*d*d)))];
 const V=P.map(([x,y])=>(p-d*x)**2+S*(q-d*y)**2);
 const fresh=V.filter((v,i)=>V.indexOf(v)===i);
 if(old.length!==4||fresh.some(v=>old.includes(v)||v===0))return null;
 return {d,p,q,old,fresh,L:[...old,...fresh]};
}
function scan(P,S,d,L,input=null){
 const k=L.length,free=k<8?k:-1,range=k+(free>=0?1:0);if(range!==8)throw Error('palette');
 const mult=d*d,n=P.map(([x,y])=>(x*x+y*y*S)*mult);
 let acceptedWords=0,consistentRankDeficient=0,maxInteger=0,wildcards=0;const classes=new Map(),matches=[];
 for(let counter=0;counter<(input?input.length:range**6);counter++){
  const index=input?input[counter]:counter;
  let s=index;const w=P.map(_=>{let k=s%range;s=Math.floor(s/range);return k;});
  let first=null,second=null;const g=[-1,-1];let impossible=false;
  for(let j=0;j<P.length;j++){
   const grp=w[j]===free?1:0;
   if(g[grp]===-1){g[grp]=j;continue;}
   const i=g[grp],row=[2*(P[j][0]-P[i][0]),2*S*(P[j][1]-P[i][1]),n[j]-n[i]-(grp?0:L[w[j]]-L[w[i]])];
   if(!first){first=row;continue;}
   const det=first[0]*row[1]-row[0]*first[1];
   if(det&&!second)second=row;
   if(!det&&(first[0]*row[2]!==row[0]*first[2]||first[1]*row[2]!==row[1]*first[2]))impossible=true;
  }
  if(!second){if(!impossible)consistentRankDeficient++;continue;}if(impossible)continue;
  const [a,b,c]=first,[f,h,i]=second,E=a*h-b*f,D=E*mult,X=c*h-b*i,Y=a*i-c*f;
  const V=P.map(([v,t])=>(X-D*v)**2+S*(Y-D*t)**2);
  for(let j=0;j<V.length;j++){
   maxInteger=Math.max(maxInteger,V[j],free!==w[j]?L[w[j]]*E*D:0);
   if(!Number.isSafeInteger(V[j])||(free!==w[j]&&!Number.isSafeInteger(L[w[j]]*E*D)))throw Error('integer overflow');
  }
  if(V.some((z,j)=>w[j]===free?(z!==V[g[1]]||z===0):z!==L[w[j]]*E*D))continue;
  acceptedWords++;if(g[1]===-1){wildcards++;matches.push([index,null]);}else {const val=V[g[1]],den=D*D,red=gcd(val,den),key=(val/red)+"/"+(den/red);classes.set(key,(classes.get(key)||0)+1);matches.push([index,key]);}
 }
 return {matches,acceptedWords,wildcards,maxCoherent:wildcards+Math.max(0,...classes.values()),newValues:classes.size,consistentRankDeficient,maxInteger};
}
function runFrame(hx,H){
 const {P,S}=frame(hx,H),records=[];
 for(const ax of axes(P,S)){
  const samples=[];let inputs=null;const signatures=new Map(),knowns=[];
  for(const h of [3,4,-2,5,-3,7,-5,8,-7,11,13]){
   const sm=probe(P,S,ax.eq,h);
   if(!sm||sm.fresh.length!==6-ax.pairs.length)continue;
   const {matches,...grade}=scan(P,S,sm.d,sm.L,inputs);inputs=matches.map(x=>x[0]);
   for(const [word,key] of matches){
    if(!signatures.has(word))signatures.set(word,[]);
    signatures.get(word).push(key);
   }
   const den=sm.d**2;
   for(let i=0;i<sm.L.length;i++){
    if(!knowns[i])knowns[i]=[];const g=gcd(sm.L[i],den);knowns[i].push((sm.L[i]/g)+'/'+(den/g));
   }
   samples.push({parameter:h,known:sm.L.length,...grade});
   if(samples.length===5)break;
  }
  if(samples.length!==5)throw Error('need five regular specializations');
  const rejected=new Set(knowns.map(v=>JSON.stringify(v))),freq=new Map();let universal=0;
  for(const index of inputs){
   const vals=signatures.get(index),key=JSON.stringify(vals);
   if(vals[0]===null)universal++;else if(!rejected.has(key))freq.set(key,(freq.get(key)||0)+1);
  }
  records.push({...ax,samples,universal,classes:[...freq.values()].sort((a,b)=>b-a),maxGeneric:universal+Math.max(0,...freq.values())});
 }
 return {hx,H,S,P,records};
}
module.exports={frame,axes,probe,scan,runFrame};
if(require.main===module)for(const [x,h] of [[0,1],[0,3],[0,4],[1,1],[1,2],[1,4]])console.log(JSON.stringify(runFrame(x,h)));
