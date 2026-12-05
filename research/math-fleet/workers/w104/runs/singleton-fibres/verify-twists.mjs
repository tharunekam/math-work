// Exact folded-power evaluation for cubic twists on full binary fields.
function multiply(a,b,modulus,q) {
  let c=0;
  while(b){if(b&1)c^=a; b>>>=1;a<<=1;if(a&q)a^=modulus;}
  return c;
}
function polynomialRemainder(a,b){
  const d=31-Math.clz32(b);
  while(a && 31-Math.clz32(a)>=d)a^=b<<(31-Math.clz32(a)-d);
  return a;
}
function gcd(a,b){while(b){const r=polynomialRemainder(a,b);a=b;b=r;}return a;}
function field(m){
  const q=2**m,N=q-1;
  let mod;
  for(let low=3;low<q;low+=2){
    const p=q|low;let x=2,ok=true;
    for(let i=1;i<=m;i++){x=multiply(x,x,p,q);if(i<=m/2&&gcd(x^2,p)!==1){ok=false;break;}}
    if(ok&&x===2){mod=p;break;}
  }
  const log=new Uint32Array(q),exp=new Uint32Array(2*N);
  for(let g=2;g<q;g++){
    let x=1,i=0;
    do {log[x]=i;exp[i]=exp[i+N]=x;i++;x=multiply(x,g,mod,q);}while(x!==1&&i<N);
    if(x===1&&i===N)return {q,mod,inv:x=>exp[N-log[x]],mul:(x,y)=>x&&y?exp[log[x]+log[y]]:0};
  }
  throw Error('No generator');
}
function replay(m){
  const {q,mod,mul,inv}=field(m),N=q*q-1;
  const trace=new Uint8Array(q);
  for(let x=0;x<q;x++){let a=x,t=0;for(let j=0;j<m;j++){t^=a;a=mul(a,a);}if(t>1)throw Error('trace');trace[x]=t;}
  const good=new Uint8Array(q);let selected=0,first=null;
  for(let c=2;c<q;c++)if(!trace[c]&&trace[inv(c^1)]){good[c]=1;selected++;if(first===null)first=c;}
  if((m>=5)!==(selected>0))throw Error('intersection');
  const counts=[];
  for(let h=0;h<3;h++){
    const d=(h*(N/3)-1+N)%N;
    const bits=d.toString(2);const hist=new Uint32Array(q);
    for(let z=0;z<q;z++){
      let a=1,b=0;
      for(const bit of bits){
        const v=mul(b,b);a=mul(a,a)^mul(z,v);b=v;
        if(bit==='1'){const next=mul(z,b);b=a^b;a=next;}
      }
      hist[b]++;if(good[z]&&b!==inv(z))throw Error('value mismatch');
    }
    let singles=0;for(let c=2;c<q;c++){if(good[c]&&hist[inv(c)]!==1)throw Error('multiple tags');if(hist[c]===1)singles++;}
    counts.push(singles);
  }
  return {m,low:mod^q,traceChoices:selected,first,nonbinarySingletonCounts:counts};
}
const result=[3,5,7,9,11,13,15,17].map(replay);
console.log(JSON.stringify(result,null,2));
