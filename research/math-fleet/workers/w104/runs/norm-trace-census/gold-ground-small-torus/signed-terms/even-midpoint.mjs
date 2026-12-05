function evenMidpoint(b,k,pm,tau,side){
const sq=x=>[0,1,3,2][x];function mul(a,b){let r=0;if(b&1)r^=a;if(b&2)r^=[0,2,3,1][a];return r}
function plus(map,e,a){const b=(map.get(e)||0)^a;if(b)map.set(e,b);else map.delete(e)}
function red(ph){let out=new Map();for(let [e,l] of ph){while(e&&e%2===0){e/=2;l=sq(l)}plus(out,e,l)}return out}
const H=2**(k+2),T=4*(b-1),C=pm===1?2:3,B=new Map([[0,tau^C^side^1]]);plus(B,1,1);plus(B,2,1);plus(B,4,1);for(let i=0;i<=k+2;i++)plus(B,2**i,1);const F=new Map();for(let j=0;j<=T;j++)if((j&T)===j)for(let [e,l] of B)plus(F,j-H+e,l);
let phases=[],A=0,Bw=0,E=0;for(let ep=0;ep<2;ep++)for(let l=0;l<4;l++){let polynomial=new Map(),finite=new Map();plus(polynomial,1,ep);
for(let [e,c] of F){const v=mul(l,c);if(e<0){plus(finite,e,v);continue}
 // v=a+omega^2, conjugate coordinate a+omega.
 for(let j=0;j<=e;j++)if((j&e)===j){let v1=v;for(let i=0;i<e-j;i++)v1=mul(v1,3);plus(polynomial,j,v1^sq(v1))}
}
const rp=red(polynomial),rf=red(finite),constant=rp.get(0)||0;rp.delete(0);if(constant>1||[...rp.values()].some(x=>x!==1))throw Error('descent');
const pole=-Math.min(0,...rf.keys()),inf=Math.max(0,...rp.keys()),num=(pole?2:0)+(inf?1:0);const sign=(ep*tau^(l>=2?1:0)^constant)?-1:1;
if(!num)A+=sign;else {Bw+=2*pole+inf+num-2;E+=inf?0:1}phases.push([ep,l,pole,inf,constant,sign])
}return {k,pm,tau,side,A,B:Bw,E,phases}
}
const cores=[10,20,34,40,68,130];console.log(JSON.stringify(cores.map(b=>{let rows=[];for(let k=-2;k<=Math.ceil(Math.log2(b))+2;k++)for(let p of [1,3])for(let t of [0,1])for(let s of [0,1])rows.push(evenMidpoint(b,k,p,t,s));return [b,Math.min(...rows.map(a=>a.A)),Math.max(...rows.map(a=>a.B)),Math.max(...rows.map(a=>a.E))]}),null,2));
