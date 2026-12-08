function excludeSmall(z){const C=BigInt(z.crt),rows=z.selected,primes=new Set(rows.map(r=>r.q)),Qmax=Math.max(...primes);let U=1;
 for(const q of [...primes].sort((a,b)=>a-b)){if(U>Qmax)break;U*=q}if(U<=Qmax||U*U>Number.MAX_SAFE_INTEGER)throw Error("filter modulus");
 const c=Number(C%BigInt(U)),u=c*c%U,P=z.L,possible=[],candidates=[];let a=0,b=1,tries=0;
 function fp(k,q){let f=0,g=1;for(const bit of k.toString(2)){const x=f*((2*g-f+q)%q)%q,y=(f*f+g*g)%q;[f,g]=bit==="0"?[x,y]:[y,(x+y)%q]}return f}
 function check(q,i,line,d){if(!primes.has(q))return;tries++;for(const row of rows){const l=row.q,t=line==="exception"?0:fp(i,l);let v=line==="ordinary"?row.m2+2-t:line==="square"?row.m2+9-t*t:row.m2+d;if((v-q)%l!==0){candidates.push([line,i,q,l]);return}}possible.push([line,i,q])}
 for(let i=0;i<P;i++){if(i%3===0)check((u+2-a+U)%U,i,"ordinary",0);else check(((u+9-a*a)%U+U)%U,i,"square",0);[a,b]=[b,(a+b)%U]}
 if(a||b!==1)throw Error("period modulo product");for(const d of [6,4,2,-24,-54])check(((u+d)%U+U)%U,d,"exception",d);
 const stat={};for(const [line,i,q,l]of candidates){const k=line+"/"+l;stat[k]=(stat[k]||0)+1}
 return {filter_modulus:U,largest_possible_prime:Qmax,period:P,preliminary_equalities:tries,second_modulus_rejections:candidates.length,by_line_and_rejection_prime:stat,possible,exit:0}
}
if(require.main===module)console.log(JSON.stringify(excludeSmall(require('./screen.json'))));
