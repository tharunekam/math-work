// Exact C5-deletion pooling certificate. Coefficient tests use integer cross multiplication.
const E=[[0,3],[0,4],[0,5],[0,8],[0,11],[1,4],[1,5],[1,6],[1,8],[1,11],[2,5],[2,6],[2,7],[2,8],[2,11],[3,6],[3,7],[3,9],[3,12],[4,7],[4,9],[4,12],[5,9],[5,12],[6,10],[6,13],[7,10],[7,13],[8,9],[8,13],[8,14],[9,10],[9,15],[10,11],[10,14],[11,12],[11,15],[12,13],[12,14],[13,15],[14,15]],vertices=Array.from({length:16},(_,i)=>i);
const edge=Array.from({length:16},()=>Array(16).fill(false));
for(const [i,j]of E)edge[i][j]=edge[j][i]=true;
const C=[0,1,2,3,4], adj=(i,j)=>(i+1)%5===j||(j+1)%5===i;
const ks=C.flatMap(i=>[0,1].map(b=>({i,b,full:[i,(i+2)%5],p:(i+(b===0?3:4))%5})));
function ok(condition,msg){if(!condition)throw Error(msg);}
const pairs=[];
for(const x of C)for(const y of C){
 let both=0,pivotFull=0,bothPivot=0;
 for(const k of ks){const fx=k.full.includes(x),fy=k.full.includes(y),px=x===k.p,py=y===k.p;
  if(fx&&fy)both++;if((fx&&py)||(fy&&px))pivotFull++;if(px&&py)bothPivot++;}
 if(adj(x,y))ok(both===0&&pivotFull===2&&bothPivot===0,"legal pair coefficient");
 else if(x===y)ok(both===4&&pivotFull===0&&bothPivot===2,"same-class pair coefficient");
 else ok(both===2&&pivotFull===2&&bothPivot===0,"distance-two pair coefficient");
 pairs.push({x,y,both,pivotFull,bothPivot});
}
for(const x of C)for(const y of [(x+2)%5,(x+3)%5]){
 const z=C.find(t=>t!==x&&t!==y&&!adj(t,x));
 const classes=[(x+4)%5,(x+1)%5,z];
 ok(new Set(classes).size===3&&classes.every(i=>i!==x&&i!==y),"illegal complement");
 const chargeEdges=[[(x+4)%5,x],[x,(x+1)%5],[y,z]].map(a=>[...a].sort().join(","));
 ok(new Set(chargeEdges).size===3&&adj(y,z),"distinct missing-edge charges");
}
for(const x of C)for(const y of C)if(!adj(x,y))ok(C.some(v=>adj(x,v)&&adj(y,v)),"shared allowed class");
ok(29n*20n>=9n*62n,"pivot lower 29/62 >=9/20");
ok(32n*5n<=3n*59n,"pivot upper 32/59 <=3/5");
ok(2n*(4n*25n+2n*9n)<=10n*25n,"same-class inclusion <=1");
ok(2n*(2n*5n+2n*3n)<=10n*5n,"distance-two inclusion <=1");
ok(54n*50n===9n*300n,"bad mass times missing-edge coefficient");
ok(3n*25n*300n <= 8n*(59n*54n-300n),"low-max 3/54 <= (4/25)*2*(59/300-1/54)");
ok(25n*300n <= 4n*(59n*54n-300n),"second-low 1/54 <=(4/25)*(59/300-1/54)");
ok((4n*59n+25n)*50n<=9n*25n*59n,"4/25+1/59<=9/50");
let calls=0,nodes=0;
function hom(mask){
 calls++;const col=Array(16).fill(-1);
 function search(depth){
  nodes++;let best=-1,csBest=null,degBest=-1;
  for(const i of vertices)if(((mask>>i)&1)&&col[i]<0){
   const cs=C.filter(c=>vertices.every(j=>col[j]<0||!edge[i][j]||adj(c,col[j])));
   if(!cs.length)return null;
   const deg=vertices.filter(j=>((mask>>j)&1)&&edge[i][j]).length;
   if(csBest===null||cs.length<csBest.length||(cs.length===csBest.length&&deg>degBest)){best=i;csBest=cs;degBest=deg;}
  }
  if(best<0)return [...col];
  if(depth===0)csBest=[0];
  for(const c of csBest){col[best]=c;const w=search(depth+1);if(w)return w;col[best]=-1;}
  return null;
 }
 return search(0);
}
const pop=m=>{let k=0;while(m){m&=m-1;k++;}return k;};
const sorted=Array.from({length:65536},(_,i)=>i).sort((a,b)=>pop(b)-pop(a)||a-b);
const maximal=[];let homoMasks=0;
for(const m of sorted){
 if(maximal.some(x=>(m&~x.mask)===0)){homoMasks++;continue;}
 const coloring=hom(m);
 if(coloring){ok(E.every(([i,j])=>!((m>>i)&1)||!((m>>j)&1)||adj(coloring[i],coloring[j])),"C5 homomorphism replay");
  maximal.push({mask:m,removed:65535-m,classes:C.map(c=>vertices.filter(i=>coloring[i]===c))});homoMasks++;}
}
const result={constants:{badMassMax:[1,300],classMin:[59,300],threshold:[1,54],missingGoodMultiplier:54,missingBadGoodMultiplier:[4,25],illegalBadBadMultiplier:[1,59],legalSamplingMin:[9,50],illegalSamplingMax:1},choicePairs:pairs,
 vega:{maximalCount:maximal.length,homoSubsetCount:homoMasks,calls,nodes,maximal},
 check:"Exact finite coefficient and graph-coloring replay only; this is not a Lean receipt or a full H1 proof."};
return result;