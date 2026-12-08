function audit() {
  const out={cases:0,scalarRanks:0,oldSpaces:0,preimages:0,extensions:0,newSpaceChecks:0,badPredictions:0,goodExtensions:0,fieldLineDeficits:0};
  function assert(b,msg){if(!b)throw Error(msg)}
  function parity(x){let p=0;while(x){p^=1;x&=x-1}return p}
  function rank(vs){let B=[];let r=0;for(let x of vs){while(x){const i=31-Math.clz32(x);if(B[i])x^=B[i];else{B[i]=x;r++;break}}}return r}
  function span(B){let a=[0];for(const b of B)a=a.concat(a.map(x=>x^b));return a}
  function spaces(B,d){let a=[{basis:[],pts:[0]}],seen=new Set(["0"]);const S=span(B);for(let i=0;i<a.length;i++){const v=a[i];if(v.basis.length>=d)continue;for(const s of S){if(v.pts.includes(s))continue;const pts=v.pts.concat(v.pts.map(x=>x^s)).sort((a,b)=>a-b),key=pts.join(",");if(!seen.has(key)){seen.add(key);a.push({basis:v.basis.concat([s]),pts})}}}return a}
  let seed=173701;function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n}
  function fromLabels(m,h,label){
    let M=Array.from({length:h},()=>Array(m).fill(0));
    for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){const v=label(i,j);for(let k=0;k<h;k++)if(v>>k&1){M[k][i]^=1<<j;M[k][j]^=1<<i}}
    return M;
  }
  function gf4mul(a,b){let c=0;for(let i=0;i<2;i++){if(b&1)c^=a;b>>=1;a<<=1;if(a&4)a^=7}return c}
  function fieldF(x,y,m){let f=0;for(let i=0;i<m;i+=4){const a=(x>>i)&3,b=(x>>(i+2))&3,c=(y>>i)&3,d=(y>>(i+2))&3;f^=gf4mul(a,d)^gf4mul(b,c)}return f}
  function run(m,h,d,M,field){
    const N=1<<m,H=1<<h;
    const scalar=Array.from({length:H},(_,l)=>Array.from({length:m},(_,i)=>M.reduce((v,rows,k)=>v^((l>>k&1)?rows[i]:0),0)));
    const ranks=scalar.map(rank);out.scalarRanks+=H-1;const R=Math.min(...ranks.slice(1));
    function evalL(l,s){return scalar[l].reduce((v,row,i)=>v^((s>>i&1)?row:0),0)}
    function image(B){return B.flatMap(s=>Array.from({length:h},(_,i)=>evalL(1<<i,s)))}
    if(field){
      assert(R===m,"field scalar rank");
      for(let s=1;s<N;s++){
        let t=0;for(let i=0;i<m;i+=2)t|=gf4mul((s>>i)&3,2)<<i;
        assert(s!==t&&t!==0&&rank(image([s,t]))===h,"field-line rank deficit");out.fieldLineDeficits++;
      }
    }
    let B=[];
    for(let step=0;step<5;step++){
      const old=spaces(B,d),S=span(B),Sset=new Set(S);
      let records=[];
      for(const V of old){
        const k=V.basis.length;assert(rank(image(V.basis))===h*k,"old rank invariant");out.oldSpaces++;
        if(k>=d)continue;
        const J=new Set(span(image(V.basis)));
        for(let l=1;l<H;l++){
          let count=0;for(let x=0;x<N;x++)if(J.has(evalL(l,x)))count++;
          assert(count<=2**(m-ranks[l])*J.size,"preimage bound");out.preimages++;
        }
        records.push({V,J,k});
      }
      let good=[];
      for(let s=1;s<N;s++)if(!Sset.has(s)){
        let predicted=false,actual=false;
        for(const {V,J,k} of records)for(const u of S){
          const v=s^u;
          let bad=false;for(let l=1;l<H;l++)if(J.has(evalL(l,v))){bad=true;break}
          const deficit=rank(image(V.basis.concat([v])))<h*(k+1);
          assert(deficit===bad,"exact extension criterion");
          out.newSpaceChecks++;predicted||=bad;actual||=deficit;
        }
        assert(actual===predicted,"union criterion");out.extensions++;
        if(predicted)out.badPredictions++;else{out.goodExtensions++;good.push(s)}
      }
      if(!good.length)break;
      B.push(good[rng(good.length)]);
      for(const V of spaces(B,d))assert(rank(image(V.basis))===h*V.basis.length,"selected rank invariant");
    }
    out.cases++;
  }
  for(let m=4;m<=8;m++)for(let h=1;h<=Math.min(3,m);h++)for(let trial=0;trial<6;trial++){
    run(m,h,2+(trial%2),fromLabels(m,h,()=>rng(1<<h)),false)
  }
  for(const m of [4,8])run(m,2,2,fromLabels(m,2,(i,j)=>fieldF(1<<i,1<<j,m)),true);
  return out;
}
console.log(JSON.stringify(audit()));
