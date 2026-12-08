function replay(){
 const W=360360,M0=1441440,Q=[17,19,31],M=M0*17*19*31,mods=[8,9,5,7,11,13];
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const pow=(a,b,m)=>{let r=1; a%=m;while(b){if(b%2)r=r*a%m;a=a*a%m;b=Math.floor(b/2)}return r};
 const mod=(a,m)=>(a%m+m)%m,assert=x=>{if(!x)throw Error("certificate failed")};
 const names=["extra free prime","extra 7","extra 11","extra 13","elevate 2","elevate 5","elevate ell","elevate q"];
 const counts=Object.fromEntries(names.map(x=>[x,0]));let union=0,qr=[];
 for(let a=1;a<W;a++){if(gcd(a,W)!==1)continue;let e=60+mod(a-1,60),l=60+a%60,ok=false;
  for(let k=0;k<names.length;k++){
    let pass=true;
    for(const m of mods){
      let B=10*a%m, target=mod(2-2*pow(a,4,m),m);
      let multipliers=k===0?Array.from({length:m-1},(_,i)=>i+1).filter(p=>gcd(p,m)===1):[k===1?7:k===2?11:k===3?13:k===4?pow(2,l,m):k===5?pow(5,l,m):k===6?pow(a,l,m):9];
      if(!multipliers.some(p=>3*pow(B*p,e,m)%m===target)){pass=false;break}
    }
    if(pass){counts[names[k]]++;ok=true}
  }
  if(ok)union++;
  let q5=(5*pow(78*a,e,W)+2*pow(a,4,W)-2)%W===0;
  let predicted=a%9===1&&a%5===1&&[2,5].includes(a%7)&&[3,8].includes(a%11)&&[1,5,8,12].includes(a%13);
  assert(q5===predicted);if(q5)qr.push(a);
 }
 assert(union===736&&counts["extra free prime"]===672&&counts["extra 7"]===64&&counts["elevate 2"]===144&&counts["elevate 5"]===32&&counts["elevate ell"]===128&&counts["elevate q"]===0&&counts["extra 11"]===0&&counts["extra 13"]===0&&qr.length===64);
 const tau=x=>{let d=0;for(let i=1;i*i<=x;i++)if(x%i===0)d+=i*i===x?1:2;return d};
 const cutoff=2*tau(M)-3,bc=Array.from({length:cutoff},(_,i)=>2*tau(gcd(i+1,M0)));
 let cells=new Map();
 for(let t=1;t<720;t+=90){let vals=Q.map(p=>Array.from({length:p-1},(_,i)=>mod(5*pow(78*(i+1),mod(t-1,p-1),p)+2*pow(i+1,4,p)-2,p)));
  for(const a of vals[0])for(const b of vals[1])for(const c of vals[2]){let key=[a,b,c].join(",");cells.set(key,(cells.get(key)||0)+1)}
 }
 let hist={},pc=0,pr=0,s17=new Set();
 for(const [key,mult] of cells){let c=key.split(",").map(Number),j=1;
  for(;j<=cutoff;j++)if(bc[j-1]*2**Q.filter((p,i)=>j%p===c[i]).length>j+2)break;
  if(j<=cutoff)hist[j]=(hist[j]||0)+mult;else{pc++;pr+=mult;s17.add(c[0])}
 }
 assert(pc===57&&pr===1648&&cells.size===1755&&cutoff===4605);
 const L=4407103153671661n,D=92021697855n,F=[[2n,2n],[3n,3n],[5n,1n],[13n,1n],[23n,1n],[29n,1n],[37n,1n],[41n,1n],[43n,1n],[47n,1n],[307n,1n]];
 const bgcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const bpow=(a,b,m)=>{let r=1n; a%=m;while(b){if(b%2n)r=r*a%m;a=a*a%m;b/=2n}return r};
 assert(F.reduce((z,[p,e])=>z*p**e,1n)===L-1n);
 assert(F.every(([p])=>{for(let i=2n;i*i<=p;i++)if(p%i===0n)return false;return true}));
 assert(bpow(10n,L-1n,L)===1n&&F.every(([p])=>bgcd(bpow(10n,(L-1n)/p,L)-1n,L)===1n));
 assert(2n*(D+1n)**4n<2n**192n&&(L-1n)%D===0n);
 const nn=Number((5n*bpow(78n*L,L-1n,BigInt(M))+2n*bpow(L,4n,BigInt(M))-2n)%BigInt(M));
 assert(nn===7985577600&&nn%M0===0&&qr.includes(Number(L%BigInt(W))));
 for(let j=1;j<=cutoff;j++)assert(2*tau(gcd(Math.abs(nn-j),M))<=j+2);
 assert(5n*78n**16n>BigInt(M)**2n+BigInt(cutoff));
 return {q3_degree4:{counts,union},q5wheel_residues:qr,joint:{cells:cells.size,cutoff,first_failure:hist,modulus:M,pass_cells:pc,pass_rows:pr,rows:[...cells.values()].reduce((a,b)=>a+b,0),pass_mod17:[...s17].sort((a,b)=>a-b)},seed:{ell:String(L),D:String(D),n_mod_M:nn,cell:Q.map(p=>nn%p),lucas_base:10,odd_divisor_count:2048}};
}
console.log(JSON.stringify(replay(),null,2));
