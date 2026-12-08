function exactUnion6409(census){
 const [l,h]=census.factors,D=6409,T=2*D,p=BigInt(l.modulus),q=BigInt(h.modulus);
 const pos=(a,m)=>(a%m+m)%m;
 function inv(a,m){let x=pos(a,m),y=m,s=1n,t=0n;while(y){let k=x/y;[x,y]=[y,x%y];[s,t]=[t,s-k*t];}if(x!==1n)throw Error("non-unit");return pos(s,m);}
 function fib(m){const f=[0n,1n];for(let k=2;k<T+2;k++)f.push((f[k-2]+f[k-1])%m);if(f[T]||f[T+1]!==1n)throw Error("period");return f;}
 const fs=[fib(p),fib(q)];
 function indices(f,m,v,parity){const sq=new Map(),s=[];for(let t=parity;t<T;t+=2){let x=f[t]**2n%m;if(!sq.has(x))sq.set(x,[]);sq.get(x).push(t);}
 for(let i=0;i<T;i+=2){const b=sq.get(pos(v-f[i],m));if(b)for(const t of b)s.push([i,t]);}return s;}
 return [0,1].map(j=>{const u=BigInt(l.profiles[j].extremizer.residue),v=BigInt(h.profiles[j].extremizer.residue),a=indices(fs[0],p,u,j),b=indices(fs[1],q,v,j),sa=new Set(a.map(x=>x[0]*T+x[1])),intersection=b.filter(x=>sa.has(x[0]*T+x[1])),n=u+p*pos((v-u)*inv(p,q),q);
 if(intersection.length||a.length!==l.profiles[j].maximum||b.length!==h.profiles[j].maximum||n%p!==u||n%q!==v)throw Error("incorrect union extremizer");
 let shifts=fs.map((f,k)=>{let m=k?q:p,delta=pos(4n*inv(5n,m),m);for(let t=0;t<T;t+=2){if(pos(f[(t+D)%T]**2n-f[t]**2n,m)!==delta)throw Error("half-period shift");}return String(delta);});
 return {parity:j,small_prime_target:String(u),large_prime_target:String(v),combined_CRT_target:String(n),combined_modulus:String(p*q),covered_by_small:a.length,covered_by_large:b.length,common:intersection,union:a.length+b.length,denominator:D**2,large_prime_points:b,even_to_odd_square_translation:shifts};
 });
}
if(typeof module!=="undefined")module.exports={exactUnion6409};
