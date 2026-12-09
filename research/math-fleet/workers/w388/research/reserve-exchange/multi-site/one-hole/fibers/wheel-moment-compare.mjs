function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
function moment(P,J,p,q){
 const M=P/(p*q);let minimum=J,global=0,sing=0,n2=0,n3=0,collision=0;const shape={},fc=new Int16Array(P);
 for(let i=0;i<P;i++)fc[i]=gcd(i,P);
 let u=0,l=0,r=0;
 for(let i=0;i<J;i++){const z=fc[i%P];u+=(z===1);l+=(z===p);r+=(z===q);}
 for(let t=0;t<P;t++){if(u<minimum){minimum=u;global=0;sing=0}if(u===minimum){global++;if(l===1&&r===1)sing++}
 const a=fc[t],b=fc[(t+J)%P];u+=(b===1)-(a===1);l+=(b===p)-(a===p);r+=(b===q)-(a===q);}
 if(minimum<1||p*q<J)return null;
 for(let t=0;t<M;t++){const U=[];for(let i=0;i<J;i++)if(gcd(t+i,M)===1)U.push(i);
 if(U.length===minimum+2)n2++;
 if(U.length!==minimum+3)continue;n3++;
 const left=new Uint16Array(p),right=new Uint16Array(q);for(const i of U){left[i%p]++;right[i%q]++;}
 const a=left.filter(c=>c===2).length,b=right.filter(c=>c===2).length;
 if(Math.max(...left)>2||Math.max(...right)>2)throw Error('three-site row');
 if(a&&b){if(a>2||b>2)throw Error('too many doubletons');shape[a+'x'+b]=(shape[a+'x'+b]||0)+1;}
 collision+=a*b;}
 const clean=(minimum+2)*(minimum+1)*n2;if(clean+collision!==sing)throw Error('moment failure');
 return {P,J,p,q,minimum,extremalOrigins:global,bothSingle:sing,baseWithTwoExtra:n2,baseWithThreeExtra:n3,clean,collision,shapes:shape};
}
const tests = [[2310,[14,15,21,30]],[30030,[22,23,26,31,48]],[510510,[26,27,32,59]]];
let ordinary_cases=0,bothSingleSum=0,totalExtremalOriginComparisons=0;
for (const [P, lengths] of tests) {
  const primes=[2,3,5,7,11,13,17].filter(p=>P%p===0);
  for(const J of lengths) for(let a=0;a<primes.length;a++) for(let b=a+1;b<primes.length;b++) {
    if(primes[a]*primes[b]<J) continue;
    const result=moment(P,J,primes[a],primes[b]);
    if(result) { ordinary_cases++; bothSingleSum+=result.bothSingle; totalExtremalOriginComparisons+=result.extremalOrigins; }
  }
}
const selected=[[6,4,2,3],[30,6,2,3],[30,6,2,5],[210,10,2,5],[210,10,2,7]];
const small_nonzero_terms=selected.map(([P,J,p,q])=>{const {minimum,bothSingle,clean,collision}=moment(P,J,p,q);return {P,J,p,q,minimum,bothSingle,clean,collision};});
console.log(JSON.stringify({ordinary_cases,small_nonzero_terms,bothSingleSum,totalExtremalOriginComparisons},null,2));
