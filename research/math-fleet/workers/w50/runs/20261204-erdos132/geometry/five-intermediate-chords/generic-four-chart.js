'use strict';
const {movingPinRing}=require('./moving-pin-ring.js');
function genericFourChart(model,index,s=37){
 const R=movingPinRing(model.h,s),{O,one,term,constant,add,sub,mul,eq,ev,mod,pow}=R,dim=1024;
 // z^i w^j is stored as T^(i+1024j). All host exponents in this test stay in [-128,128].
 const P=model.P.map(([a,j])=>[term(a,j),term(-a,-j)]),old=[],A=[],W=term(dim,0),Wi=term(-dim,0);
 const dist=(p,q)=>mul(sub(p[0],q[0]),sub(p[1],q[1]));
 for(let i=0;i<5;i++)for(let j=0;j<i;j++){
  const h=dist(P[i],P[j]);if(!old.some(a=>eq(a.h,h)))old.push({h,x:mul(P[i][0],P[j][1]),y:mul(P[i][1],P[j][0])});
  const t=mul(P[i][0],P[j][0]);if(!A.some(e=>eq(e,t)))A.push(t);
 }
 if(old.length!==4)throw Error('four old spokes required');
 const charts=[];
 for(let i=0;i<5;i++)for(let j=0;j<4;j++){const [a,b]=P[i],u=mul(a,sub(old[j].x,one)),v=mul(b,sub(old[j].y,one));
  charts.push({kind:'circle',pin:i,h:j,S:[add(a,mul(u,W)),add(b,mul(v,Wi))]});
 }
 for(const [j,t] of A.entries())charts.push({kind:'bisector',j,S:[mul(t,W),W]});
 if(index===undefined)return charts.length;
 const chart=charts[index],pins=P.concat([chart.S]),L=old.map(v=>v.h);
 for(const pin of P){const d=dist(chart.S,pin);if(!L.some(h=>eq(h,d)))L.push(d);}
 const n=L.length;if(n!==7&&n!==8)throw Error('bad generic seed palette');
 const at=p=>p.map(ev),np=pins.map(at),H=L.map(ev),Hd=new Set(H);
 if(Hd.size!==n||Hd.has(0))throw Error('singular sample palette');
 const cross=(a,b,c,d)=>sub(mul(a,d),mul(b,c)),cr=(a,b,c,d)=>mod(a*d-b*c);
 const candidates=pins.map(([x,y])=>[x,y,one]),values=np.slice();let words=0,norm=0;
 function save(X,Y,D,x,y){if(candidates.some(([a,b,d])=>eq(mul(a,D),mul(X,d))&&eq(mul(b,D),mul(Y,d))))return;
  candidates.push([X,Y,D]);values.push([x,y]);
 }
 save(O,O,one,0,0);
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<5;k++){
  if(n===8&&(i!==0||j!==1||k!==2))continue;
  const u=sub(P[j][1],P[i][1]),v=sub(P[j][0],P[i][0]),w=sub(P[k][1],P[i][1]),t=sub(P[k][0],P[i][0]),D=cross(u,v,w,t),dd=mul(D,D),[U,V,B,T,d]=[u,v,w,t,D].map(ev);
  if(!d)throw Error('singular anchor frame');const iv=pow(d,-1);
  for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let c=0;c<n;c++){
   words++;const e=mod(H[a]-H[b]),f=mod(H[a]-H[c]),x=mod(cr(e,V,f,T)*iv),y=mod(cr(U,e,B,f)*iv);
   if(mod((x-np[i][0])*(y-np[i][1]))!==H[a])continue;norm++;
   const labels=new Set(H);for(const [a,b] of np)labels.add(mod((x-a)*(y-b)));if(labels.size>8)continue;
   const E=sub(L[a],L[b]),F=sub(L[a],L[c]),X=cross(E,v,F,t),Y=cross(u,E,w,F),sp=p=>mul(sub(X,mul(D,p[0])),sub(Y,mul(D,p[1])));
   if(!eq(sp(P[i]),mul(dd,L[a]))||eq(mul(X,Y),dd))continue;
   const z=L.map(h=>mul(dd,h));for(const p of pins){const h=sp(p);if(!z.some(q=>eq(q,h)))z.push(h);}if(z.length>8)continue;
   save(X,Y,D,x,y);
  }
 }
 const edges=values.map(([x,y],i)=>values.slice(0,i).map(([u,v])=>mod((x-u)*(y-v)))),first=[0,1,2,3,4,5];let maximum=6,nodes=0;
 function visit(selected,start,used){maximum=Math.max(maximum,selected.length);nodes++;
  for(let i=start;i<values.length;i++){if(selected.length+values.length-i<=maximum)break;const p=new Set(used);for(const y of selected)p.add(edges[i][y]);if(p.size<=8)visit([...selected,i],i+1,p);}
 }
 visit(first,6,Hd);return {index,kind:chart.kind,...(chart.kind==='circle'?{pin:chart.pin,old:chart.h}:{axis:chart.j}),hues:n,words,residueNorm:norm,points:values.length,nodes,maximum};
}
module.exports={genericFourChart};
if(require.main===module){const q=require('./cover-4.json').terminal.filter(z=>z.d===1&&z.H.length===4)[Number(process.argv[2])];console.log(JSON.stringify(Array.from({length:genericFourChart(q)},(_,i)=>genericFourChart(q,i))));}
