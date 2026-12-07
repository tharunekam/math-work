function sums(A) {
  const S=new Set();for(let j=0;j<A.length;j++)for(let i=0;i<=j;i++)S.add(A[i]+A[j]);return S;
}
function b3(A) {
  const t=new Set();for(let i=0;i<A.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){
    const v=A[i]+A[j]+A[k];if(t.has(v))return false;t.add(v);
  }return true;
}
function delta(A,B) {let d=0;for(const s of A)if(!B.has(s))d++;return d;}
function check(A,B) {
  if(A.length!==B.length||!b3(A)||!b3(B))throw Error('input');
  const n=A.length,S=sums(A),U=sums(B),L=delta(S,U),missing=A.filter(a=>!B.includes(a)).length;
  if(L!==delta(U,S))throw Error('symmetric count');
  if(missing&&(L<n-1||L===n-1&&missing!==1))throw Error('minimum distance');
  if(L<missing*(n-missing-1)||2*L>missing*(2*n-missing+1))throw Error('literal loss bounds');
  const loss=A.map(a=>[a,A.filter(x=>!U.has(a+x)).length]).sort((a,b)=>a[1]-b[1]);
  const [p,q]=[loss[0][0],loss[1][0]].sort((a,b)=>a-b),eta=loss[0][1]+loss[1][1];
  if(n*eta>4*L)throw Error('star losses');
  const good=A.filter(x=>U.has(p+x)&&U.has(q+x)),d=q-p;
  if(good.length<n-eta)throw Error('missing overlap bound');
  if(good.length>Math.floor((2*n+1)/3)){
    const old=B.find(b=>B.includes(b+d));if(old===undefined)throw Error('native threshold');
    const shift=p-old;
    if(good.some(x=>!B.includes(x+shift)))throw Error('wrong direct alignment');
    if((n-eta)*(n-eta+1)/2-n>L&&shift!==0)throw Error('spurious translation');
  }
  return {n,oneSidedEdits:L,missingSites:missing};
}
function main(){
  const seed=[0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566,3313,3722,5090,5665,7016];
  let tested=0,equality=0,upper=0;const minimum=[];
  for(let n=8;n<=20;n++){
    const C=seed.slice(0,n-1),a=100*C.at(-1)+1000,R=[...C,a];
    const witness=check(R,C.concat(a+C[1]-C[0]));if(witness.oneSidedEdits!==n-1)throw Error('not sharp');
    minimum.push(witness);
    const values=[...new Set([a+1,a+2,a+C[2]-C[0],a+C[3]-C[1],a+C[4]-C[2],a+999])];
    for(const b of values){
      const x=check(R,C.concat(b));tested++;if(x.oneSidedEdits===n-1)equality++;
    }
    const short=C.slice(0,-1),far=a*8;
    const other=short.concat(a+123,far);
    const changed=check(R,other);if(changed.missingSites!==2)throw Error('two-site');
    for(const B of [R.map(x=>x+1),R.map(x=>2*a-x).sort((a,b)=>a-b),other]){
      const z=check(R,B);tested++;if(z.oneSidedEdits>n-1)upper++;
    }
  }
  return {nRange:[8,20],additionalComparisons:tested,sharpComparisons:equality,otherCertified:upper,minimum};
}
if(typeof process!=='undefined'&&process.argv)console.log(JSON.stringify(main(),null,2));