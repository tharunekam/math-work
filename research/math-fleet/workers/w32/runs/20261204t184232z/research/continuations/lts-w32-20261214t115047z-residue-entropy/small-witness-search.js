function select(input){const row=input.rows.find(r=>r.si===1&&r.n===36),N=([x,y],[u,v]=[0,0])=>(x-u)**2-(x-u)*(y-v)+(y-v)**2,gcd=(a,b)=>b?gcd(b,a%b):a;let seed=35285123;const ri=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
const pin=[-10,-2],target=[-15,-7],m=5;
function pick(W,a){let ix=new Set([W.findIndex(b=>String(b)===String(a))]);while(ix.size<m)ix.add(ri(W.length));return [...ix].map(i=>W[i])}
let best=null,feasible=0;
for(let i=0;i<50000;i++){let A=pick(row.A,pin),B=pick(row.B,target),P=[...new Set(A.flatMap(a=>B.map(b=>N(a,b))))].sort((a,b)=>a-b);if(P.reduce(gcd,0)!==1||!row.ps.every(p=>P.some(L=>L%p===0)))continue;feasible++;if(!best||P.length<best.palette.length)best={A,B,palette:P,R2:Math.max(...A.concat(B).map(a=>N(a))),pin,target,L:25,ps:row.ps,qs:row.qs,sets:row.sets,roots:row.roots,P:row.P}}
return {classification:"RESEARCH_ONLY",proposals:50000,feasible,best}}
console.log(JSON.stringify(select(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
