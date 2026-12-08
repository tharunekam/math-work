"use strict";
function symbolicFive(){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),zero=()=>Array(64).fill(0),scalar=(a,k)=>a.map(x=>x*k),plus=(a,b,e=1)=>a.map((x,i)=>x+e*b[i]),times=(a,b)=>{const v=zero();for(let i=0;i<64;i++)if(a[i])for(let j=0;j<64;j++)if(b[j]){if((i>>3)+(j>>3)>7||(i&7)+(j&7)>7)throw Error("degree overflow");v[i+j]+=a[i]*b[j];}return v;},lin=(a,b,c)=>{const v=zero();v[0]=a;v[8]=b;v[1]=c;return v;},primitive=a=>{const g=a.reduce(gcd,0),h=a.findLast(x=>x!==0);return g?a.map(x=>x/(Math.sign(h)*g)):a;};
 const S=[lin(0,0,0),lin(1,0,0),lin(0,1,0),lin(1,1,0),lin(0,0,1)],ls=[lin(1,0,0),lin(0,1,0),lin(1,1,0),lin(-1,1,0),lin(0,0,1),lin(-1,0,1),lin(0,-1,1),lin(-1,-1,1)],L=ls.map(a=>times(a,a)),one=S[1],base=[];
 function line(v,b){if(v.slice(1).every(x=>!x))return;const h=primitive(v);if(!b.some(a=>a.every((x,i)=>x===h[i])))b.push(h);}
 for(const [i,v] of ls.entries()){line(v,base);for(const w of ls.slice(i+1)){line(plus(v,w),base);line(plus(v,w,-1),base);}}
 function strip(f,d){const pivot=d.findLastIndex(Boolean);let z=f.slice(),q=zero();if(pivot<=0)return null;
 for(let j=63;j>=0;j--)if(z[j]){if((j>>3)<(pivot>>3)||(j&7)<(pivot&7))return null;const v=z[j]/d[pivot];if(!Number.isInteger(v))return null;q[j-pivot]=v;for(let i=0;i<=pivot;i++)if(d[i])z[i+j-pivot]-=v*d[i];}return q;}
 const catalog=[];
 for(let i=0;i<8;i++)for(let j=0;j<8;j++){const b=base.slice();let empty=false;
 for(const h of [-1,1])for(const k of [-1,1]){const v=plus(plus(one,scalar(ls[i],h)),scalar(ls[j],k));if(v.every(x=>!x))empty=true;line(v,b);}
 if(empty)continue;const X=plus(plus(one,L[i]),L[j],-1);
 const rows=S.slice(2).map(P=>L.map(v=>{let f=primitive(plus(plus(plus(L[i],times(P,P)),times(X,P),-1),v,-1));if(f.some(Boolean))for(const l of b)for(;;){const z=strip(f,l);if(!z)break;f=primitive(z);}return f;}));catalog.push({i,j,rows});}
 return catalog;
}
function gradeSymbolic(C){
 const P=65521,mod=a=>(a%P+P)%P,trim=a=>{let i=a.length;while(i&&!a[i-1])i--;return a.slice(0,i);},inv=a=>{let y=1,p=P-2;while(p){if(p&1)y=mod(y*a);a=mod(a*a);p>>=1;}return y;},gcd=(a,b)=>{a=trim(a);b=trim(b);while(b.length){let v=a.slice();const L=inv(b.at(-1));while(v.length>=b.length){const d=v.length-b.length,c=mod(L*v.at(-1));for(let i=0;i<b.length;i++)v[i+d]=mod(v[i+d]-c*b[i]);v=trim(v);}a=b;b=v;}return a;};
 const result=[];const tests=[7,11,23,41,103,211];
 for(const {i,j,rows} of C){let live=[];for(let a=0;a<8;a++)for(let b=0;b<8;b++)for(let c=0;c<8;c++)live.push([a,b,c]);
 for(const t of tests){const rho=rows.map(r=>r.map(f=>{let deg=-1,u=Array(8).fill(0);for(let i=0;i<8;i++)for(let j=0;j<8;j++)if(f[8*i+j]){deg=Math.max(deg,j);let z=f[8*i+j];for(let k=0;k<i;k++)z=mod(z*t);u[j]=mod(u[j]+z);}const v=trim(u);return {v,stable:v.length===deg+1};}));
 live=live.filter(w=>{const H=w.map((v,k)=>rho[k][v]);if(!H.some(q=>q.stable&&q.v.length))return true;return gcd(gcd(H[0].v,H[1].v),H[2].v).length!==1;});if(!live.length)break;}result.push({i,j,live});}return result;
}
module.exports={symbolicFive,gradeSymbolic};
if(require.main===module){
 const assert=require("node:assert/strict");for(let d=2;d*d<=65521;d++)assert(65521%d!==0);
 const C=symbolicFive();assert.equal(C.length,56);const tr=C.map(z=>({...z,rows:z.rows.map(r=>r.map(f=>f.map((v,i)=>f[8*(i%8)+(i>>3)])))}));const counts=[C,tr].map(Q=>gradeSymbolic(Q).reduce((a,z)=>a+z.live.length,0));assert.deepEqual(counts,[0,0]);console.log(JSON.stringify({endpointPairs:56,labelTriples:28672,remaining:counts}));
}
