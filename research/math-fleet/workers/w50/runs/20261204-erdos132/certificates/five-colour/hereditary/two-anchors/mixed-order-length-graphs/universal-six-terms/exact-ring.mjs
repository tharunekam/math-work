export function cusp(){
 const phi=[1,1,0,-1,-1,-1,0,1,1], mod=n=>(n%30+30)%30,U=[1,7,11,13,17,19,23,29],one=[1,0,0,0,0,0,0,0],X=[0,1,0,0,0,0,0,0];
 const eq=(a,b)=>a.every((x,i)=>x===b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]);
 function mul(a,b){const v=Array(15).fill(0);
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)v[i+j]+=a[i]*b[j];
 for(let i=14;i>=8;i--)for(let j=0;j<8;j++)v[i-8+j]-=v[i]*phi[j];
 if(v.some(x=>!Number.isSafeInteger(x)))throw Error('integer range');return v.slice(0,8);}
 const P=[one];for(let j=1;j<=30;j++)P.push(mul(P.at(-1),X));
 if(!eq(P[30],one)||P.slice(1,30).some(v=>eq(v,one)))throw Error('wrong multiplicative order');
 const val=(b,q,k=1)=>sub(sub(one,P[mod(b*k)]),P[mod(q*k)]);
 let rows=[];
 for(let b=-4;b<=4;b++)if(b)for(let q=-4;q<=4;q++)if(q&&b+q!==0){
  const v=val(b,q),w=val(b,q,-1),phase=P.slice(0,30).findIndex(z=>eq(v,mul(z,w)));
  if(phase<0)continue;
  const norm=U.reduce((a,h)=>mul(a,val(b,q,h)),one);if(norm.slice(1).some(Boolean))throw Error('nonrational norm');
  rows.push({b,q,phase,norm:norm[0],lengthAtMostOne:b*q<0});
 }return rows;
}