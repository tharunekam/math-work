'use strict';
const assert=require('node:assert/strict');
const {models}=require('./pasch-cone-fillings.cjs');

function twelveNet(){
 const P=[],H=[],meta=[],dlabels=new Map();let id=12;
 const val=(g,v)=>4*g+v;
 for(let d=1;d<=3;d++){
  const cos=[[0,d],Array.from({length:4},(_,i)=>i).filter(i=>i!==0&&i!==d)];
  const labels=Array.from({length:3},(_,g)=>cos.map((C,u)=>{const label=id++;dlabels.set([g,d,u].join(','),label);return label;}));
  H.push(labels.flat());
  for(let i=0;i<2;i++)for(let j=0;j<2;j++){
   const k=i^j,a=cos[i],b=cos[j],c=cos[k],ordered=[val(0,a[0]),val(1,b[0]),val(2,(a[0]^b[0])^d),val(0,a[1]),val(1,b[1]),val(2,a[0]^b[0])];
   P.push([...ordered,labels[0][i],labels[1][j],labels[2][k]]);meta.push({d,i,j,k});
  }
 }
 for(const p of P)p.push(...Array.from({length:4},()=>id++));
 const n=id,lines=[],op=Array.from({length:n},()=>new Int16Array(n).fill(-1));
 const add=(a,b,c)=>{const fresh=op[a][b]<0;for(const [i,j,k]of [[a,b,c],[b,c,a],[c,a,b]]){
 if(op[i][j]>=0&&op[i][j]!==k)throw Error('conflict');op[i][j]=op[j][i]=k;}if(fresh)lines.push([a,b,c]);};
 for(let a=0;a<4;a++)for(let b=0;b<4;b++)add(a,4+b,8+(a^b));
 for(let d=1;d<=3;d++)for(let g=0;g<3;g++){const c=[[0,d],Array.from({length:4},(_,i)=>i).filter(v=>v!==0&&v!==d)];c.forEach((p,j)=>add(val(g,p[0]),val(g,p[1]),dlabels.get([g,d,j].join(','))));}
 for(const h of P)add(...h.slice(6,9));
 return {n,P,H,planes:P,op,lines,meta};
}
function prove(){
 const n=twelveNet();
 assert.equal(n.n,78);assert.equal(n.lines.length,46);
 assert.equal(n.P.length,12);assert.equal(n.H.length,3);
 for(let i=0;i<12;i++)for(let j=0;j<i;j++){
   const common=n.P[i].filter(x=>n.P[j].includes(x));
   assert.equal(common.length,3);
   assert.equal(n.op[common[0]][common[1]],common[2]);
   assert.equal(common.filter(x=>x<12).length,n.meta[i].d===n.meta[j].d?2:3);
 }
 const mult=Array.from({length:78},(_,i)=>n.P.filter(p=>p.includes(i)).length);
 assert.deepEqual(mult,[...Array(12).fill(6),...Array(18).fill(2),...Array(48).fill(1)]);
 for(const H of n.H){const lines=n.lines.filter(l=>l.every(v=>H.includes(v)));
   assert.equal(lines.length,4);assert.ok(H.every(v=>lines.filter(l=>l.includes(v)).length===2));}
 const overlaps=[];
 for(const M of models){
   const h={};
   for(let i=0;i<M.pasches.length;i++){
     const six=new Set(M.pasches[i].flat()),nine=new Set(six);
     for(const x of six)for(const y of six)if(x!==y)nine.add(M.op[x][y]);
     const privatePoints=Array.from({length:13},(_,j)=>j).filter(x=>!nine.has(x));
     assert.equal(privatePoints.length,4);
     const product=new Set();for(const [j,x] of privatePoints.entries())for(const y of privatePoints.slice(0,j))product.add(M.op[x][y]);
     assert.equal(product.size,6);assert.ok([...product].every(x=>six.has(x)));
     for(let j=0;j<i;j++){const other=new Set(M.pasches[j].flat()),k=[...six].filter(v=>other.has(v)).length;h[k]=1+(h[k]||0);}
   }
   overlaps.push(h);
 }
 assert.deepEqual(overlaps,[{2:39,3:39},{2:18,3:10}]);
 return {netPoints:12,internalLines:16,intercalatePlanes:12,additionalDistinctDiagonalPlanes:3,intercalatePlaneUnion:78,
  diagonalProducts:18,privatePoints:48,knownLines:46,distinctPaschIntersections:overlaps};
}
if(require.main===module)console.log(JSON.stringify(prove(),null,2));
module.exports={twelveNet,prove};
