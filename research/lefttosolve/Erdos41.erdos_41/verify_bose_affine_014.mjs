import {readFileSync} from 'node:fs';
function tower(record){
 const p=BigInt(record.p),f=record.z_minimal.map(BigInt),d=f.length-1,q=p**BigInt(d);
 const norm=x=>(x%p+p)%p,Z=()=>Array(d).fill(0n),one=Z();one[0]=1n;
 const z=Z();if(d===1)z[0]=norm(-f[0]);else z[1]=1n;
 function plus(a,b){return a.map((x,i)=>norm(x+b[i]));}
 function mul(a,b){
   const t=Array(2*d-1).fill(0n);for(let i=0;i<d;i++)for(let j=0;j<d;j++)t[i+j]+=a[i]*b[j];
   for(let k=t.length-1;k>=d;k--){const c=norm(t[k]);for(let i=0;i<d;i++)t[k-d+i]-=c*f[i];}
   return t.slice(0,d).map(norm);
 }
 const I=[one,Z(),Z(),Z()],U=[Z(),one,Z(),Z()];
 function prod(a,b){let v=Array.from({length:7},Z);
  for(let i=0;i<4;i++)for(let j=0;j<4;j++)v[i+j]=plus(v[i+j],mul(a[i],b[j]));
  for(let i=6;i>=4;i--){const c=mul(v[i],z);v[i-4]=plus(v[i-4],c);v[i-3]=plus(v[i-3],c);}return v.slice(0,4);}
 function power(x,e){let a=I;while(e){if(e%2n)a=prod(a,x);e/=2n;if(e)x=prod(x,x);}return a;}
 function eq(a,b){return a.every((ar,i)=>ar.every((v,j)=>v===b[i][j]));}
 function nz(v){return v.some(x=>x!==0n);}
 function scalar(a){return !a.slice(1).some(nz);}
 function rank(){let row=[0],v=I,period=null;for(let k=1;k<=(row.length+1)**3;k++){
   v=prod(v,U);if(scalar(v)){period=k;break;}if(!nz(v[2])&&!nz(v[3]))row.push(k);
   if(row.length>20)throw Error("unexpected chart length");
 }return {row,period};}
 return {q,U,prod,power,eq,scalar,rank};
}
function classify(data){
 const types=[],orders=[];
 for(const rec of data.tower_tests){
  const a=tower(rec),u=a.U,q=a.q,fr=a.power(u,q);
  if(a.eq(fr,u)||!a.eq(a.power(fr,q*q),u))continue;
  const row=a.rank();types.push({p:rec.p,q:rec.q,minimal:rec.z_minimal,...row});
  if(row.row.length<5)continue;
  const order=q**3n-1n;let m=order,fac=[];
  for(let d=2n;d*d<=m;d++)if(m%d===0n){fac.push(d);while(m%d===0n)m/=d;}if(m>1n)fac.push(m);
  if(!a.scalar(a.power(u,order)))throw Error("non-scalar full power");
  const tests=fac.map(prime=>({prime:String(prime),power:a.power(u,order/prime).map(c=>c.map(String))}));
  const primitive=tests.every(test=>test.power.slice(1).some(c=>c.some(x=>x!=="0")));
  orders.push({q:String(q),row:row.row,order:String(order),tests,primitive});
 }
 if(types.length!==41||orders.length!==3||orders.filter(o=>o.primitive).length!==1||
    orders.find(o=>o.primitive).q!=="5")throw Error("factor-type certification");
 return {towers:data.tower_tests.length,type13:types.length,nonfree:types,orderTests:orders};
}
const data=JSON.parse(readFileSync(new URL('singer-uniform-014.json',import.meta.url),'utf8'));
console.log(JSON.stringify(classify(data),null,2));
