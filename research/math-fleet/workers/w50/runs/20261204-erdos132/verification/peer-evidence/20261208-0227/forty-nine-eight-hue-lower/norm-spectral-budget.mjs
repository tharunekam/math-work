function field7(){
 const p=7,n=49,mod=x=>(x%7+7)%7,pack=(x,y)=>mod(x)+7*mod(y),x=u=>u%7,y=u=>Math.floor(u/7),add=(u,v)=>pack(x(u)+x(v),y(u)+y(v)),neg=u=>pack(-x(u),-y(u)),sub=(u,v)=>add(u,neg(v)),mul=(u,v)=>pack(x(u)*x(v)-y(u)*y(v),x(u)*y(v)+y(u)*x(v)),norm=u=>mod(x(u)**2+y(u)**2),conj=u=>pack(x(u),-y(u)),dot=(u,v)=>mod(x(u)*x(v)+y(u)*y(v)),inv=u=>{for(let j=1;j<49;j++)if(mul(u,j)===1)return j;throw Error()};
 return {mod,n,pack,x,y,add,neg,sub,mul,norm,conj,dot,inv};
}

function eigenCertificate(){
 const F=field7(),V=Array.from({length:49},(_,i)=>i),H=V.filter(i=>F.norm(i)===1);
 const conv=v=>V.map(i=>H.reduce((s,h)=>s+v[F.sub(i,h)],0));
 let d=V.map(i=>i?0:1),powers=[d],traces=[],cof=[1];
 for(let k=1;k<=6;k++){d=conv(d);powers.push(d);const t=(49*d[0]-8**k)/8;if(!Number.isInteger(t))throw Error('trace');traces.push(t);
  let u=0;for(let j=1;j<=k;j++)u+=cof[k-j]*traces[j-1];if(u%k)throw Error('Newton');cof.push(-u/k)}
 const desc=cof, asc=desc.slice().reverse();let values=V.map(i=>asc.reduce((sum,v,k)=>sum+v*powers[k][i],0));
 if(!values.every(v=>v===values[0]))throw Error('operator');let shifted=[0];
 for(const a of desc){const q=Array(shifted.length+1).fill(0);for(let j=0;j<shifted.length;j++){q[j]+=3*shifted[j];q[j+1]+=shifted[j]}q[0]+=a;shifted=q}while(!shifted.at(-1))shifted.pop();
 if(!shifted.every(x=>x>0))throw Error('positive half line');return {unit:H,power_sums:traces,coefficients_descending:desc,operator_constant:values[0],shifted_coefficients_ascending:shifted}
}
function mass(){let cases=0,violations=[];for(let t=0;t<=35;t++)for(let u=0;u+t<=49;u++){let s=2*t+u;cases++;if(15*t+4*u>7*s && 5*s*s+147*(s+2*t)>=98*(7*s+1))violations.push({t,u})}if(violations.length)throw Error('mass');return {cases,violations}}

console.log(JSON.stringify({eigen:eigenCertificate(),mass:mass()},null,2));
