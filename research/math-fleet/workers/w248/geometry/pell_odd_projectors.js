// Exact arithmetic in Z[u] with u^2=3u+1; Delta=2u-3 has Delta^2=13.
function pellOddDigitAudit(digits) {
 const z=[0n,0n],one=[1n,0n],mone=[-1n,0n],u=[0n,1n],um3=[-3n,1n],delta=[-3n,2n];
 const add=(x,y)=>[x[0]+y[0],x[1]+y[1]],mul=(x,y)=>[x[0]*y[0]+x[1]*y[1],x[0]*y[1]+x[1]*y[0]+3n*x[1]*y[1]],minus=x=>[-x[0],-x[1]];
 const mm=(a,b)=>[add(mul(a[0],b[0]),mul(a[1],b[2])),add(mul(a[0],b[1]),mul(a[1],b[3])),add(mul(a[2],b[0]),mul(a[3],b[2])),add(mul(a[2],b[1]),mul(a[3],b[3]))];
 const projs=[[u,one,one,um3],[um3,mone,mone,u]], identity=[one,z,z,one];
 function pow(q,n){if(n<0)throw Error('invalid power');let v=one;while(n){if(n%2)v=mul(v,q);q=mul(q,q);n=Math.floor(n/2);}return v;}
 const odd=digits.reduce((a,b)=>a+b+1,0)%2;if(!odd)throw Error('odd-cost marking word required');let split=digits.findIndex(a=>a!==3);if(split<0)throw Error('missing defect');const cy=[...digits.slice(split),...digits.slice(0,split)],blocks=[];for(const a of cy){if(a!==3)blocks.push([a,0]);else blocks.at(-1)[1]++;}
 const t=blocks.length;if(t>20)throw Error('audit is for a small finite witness');
 let terms=0,nonzero=0,sum=z;
 for(let mask=0;mask<2**t;mask++){let M=identity,e=0,sg=0;for(let h=0;h<t;h++){let [a,r]=blocks[h],s=(mask>>h)&1;M=mm(mm(M,[[BigInt(a),0n],one,one,z]),projs[s]);e+=(s?-r:r);if(s)sg+=r;}
  let v=add(M[0],M[3]);if(sg%2)v=minus(v);if(v[0]%2n||v[1]%2n)throw Error('nonvanishing mod-2 coefficient');
  terms++;if(v[0]||v[1])nonzero++;sum=add(sum,mul(v,pow(e<0?[-3n,1n]:u,Math.abs(e))));
 }
 let prod=identity;for(const a of digits)prod=mm(prod,[[BigInt(a),0n],one,one,z]);const trace=add(prod[0],prod[3]),claimed=mul(pow(delta,t),trace);if(claimed.join()!==sum.join())throw Error('sum of paths does not reconstruct exact trace');
 return{digits,cost:digits.reduce((a,b)=>a+b+1,0),trace:trace[0].toString(),defects:t,projector_terms:terms,nonzero_projector_terms:nonzero,all_coefficients_divisible_by_two:true};
}

console.log(JSON.stringify([[2,2,2,3,3,3,2,2,3,4,4,2,4],[2,2,2,4,2,4,4,3,2,2,3,3,3]].map(pellOddDigitAudit),null,2));
