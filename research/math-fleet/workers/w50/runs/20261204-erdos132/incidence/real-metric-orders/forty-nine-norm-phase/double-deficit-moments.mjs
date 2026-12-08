function field7(){
 const p=7,n=49,mod=x=>(x%7+7)%7,pack=(x,y)=>mod(x)+7*mod(y),x=u=>u%7,y=u=>Math.floor(u/7),add=(u,v)=>pack(x(u)+x(v),y(u)+y(v)),neg=u=>pack(-x(u),-y(u)),sub=(u,v)=>add(u,neg(v)),mul=(u,v)=>pack(x(u)*x(v)-y(u)*y(v),x(u)*y(v)+y(u)*x(v)),norm=u=>mod(x(u)**2+y(u)**2),conj=u=>pack(x(u),-y(u)),dot=(u,v)=>mod(x(u)*x(v)+y(u)*y(v)),inv=u=>{for(let j=1;j<49;j++)if(mul(u,j)===1)return j;throw Error()};
 return {mod,n,pack,x,y,add,neg,sub,mul,norm,conj,dot,inv};
}

const T=[1,3,7,8,10,11,13,19,20,21,22,24,25,26,29,31,36,37,40,41,44,45,47,48],F=field7();let table=[];for(let k=7;k<=36;k++){let max=0,no=[];for(let t=1;t<=k-5;t++){let j=k-4-t,d=(7-t%7)%7;if(j<7&&t>8*j&&d>=j)no.push(t);else max=t}table.push({k,max,excluded:no})}
let rich=[];for(let t=0;t<=28;t++)for(let u=0;t+u<=49;u++){let s=2*t+u,E=6*s+1;if(2*E<=29*t+8*u&&E<=10*t+16*u&&980*E<=53*s*s+1323*(s+2*t))rich.push([t,u])};
const degrees=T.map(x=>{const d=Array(7).fill(0);for(let y of T)if(x!==y)d[F.norm(F.sub(x,y))]++;return d.slice(1)});const max=Array.from({length:6},(_,i)=>Math.max(...degrees.map(d=>d[i]))),edges=degrees.reduce((s,d)=>s+d[0],0)/2;if(T.length!==24||edges!==52||Math.max(...max)>5||rich.some(([t,u])=>49-t-u>12)||Math.max(...table.map(a=>a.max))!==28)throw Error('invalid');
console.log(JSON.stringify({bounds:table,six_hue_necessary:rich,witness:{T,max,edges}},null,2));
