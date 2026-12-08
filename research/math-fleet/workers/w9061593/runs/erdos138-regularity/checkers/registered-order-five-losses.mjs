// Exact modular Fourier moment sanity checks and registered integer losses.
const mod=(x,p)=>(x%p+p)%p;
const pow=(x,n,p)=>{let v=1;for(let i=0;i<n;i++)v=mod(v*x,p);return v;};
const modulus=421;let cubes=0,freq=0;
function each(p,n,cb,ws=[]){if(ws.length===n){cb(ws);return;}for(let i=0;i<p;i++)each(p,n,cb,[...ws,i]);}
function vertex(f,x,t){let v=1;for(let mask=0;mask<1<<t.length;mask++){
 let y=x;for(let i=0;i<t.length;i++)if((mask>>i)&1)y+=t[i];
 v=mod(v*f[y%f.length],modulus);}return v;}
for(const p of [3,5,7])for(let s=3;s<=5;s++)for(let seed=0;seed<4;seed++){
 const f=Array.from({length:p},(_,i)=>((i*i+3*i+2*seed+i*seed)%5)-2);
 const w=Array.from({length:modulus-2},(_,i)=>i+2).find(j=>pow(j,p,modulus)===1);
 let full=0,mom=0;each(p,s,t=>{for(let x=0;x<p;x++){full=mod(full+vertex(f,x,t),modulus);cubes++;}});
 each(p,s-2,t=>{const g=f.map((_,x)=>vertex(f,x,t));
  for(let a=0;a<p;a++){
   let F=0,bar=0;for(let x=0;x<p;x++){F=mod(F+g[x]*pow(w,(a*x)%p,modulus),modulus);bar=mod(bar+g[x]*pow(w,mod(-a*x,p),modulus),modulus);}
   mom=mod(mom+pow(mod(F*bar,modulus),2,modulus),modulus);freq++;
  }});
 if(mod(p*full,modulus)!==mom)throw Error('signed exact fourth moment');
}
let b=911n;const vals=[];for(let i=0;i<3;i++){b=1063n*b+1355n;vals.push(b.toString());}
if(b>=(1n<<40n))throw Error('registered exponent');
if(7655+120*41>12575 || 650+10*41>1060 || 12575>=16389 || 1060>=1100)throw Error('terminal reserve');
console.log(JSON.stringify({cubes,freq,trim_exponents:vals}));