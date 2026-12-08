const replay = function replay(){
  const v2=x=>{if(x===0n)throw Error("zero");if(x<0n)x=-x;let n=0;while(x%2n===0n){n++;x/=2n}return n};
  const assert=(x,msg)=>{if(!x)throw Error(msg)};
  let pair=0, gram=0, diff=0, residue=0, budget=0, squares=0;
  for(let a=0;a<=80;a++)for(let b=0;b<=80;b++){
    let k=a+b,q=Math.max(a,b);
    let d=(1n<<BigInt(k))+1n;
    assert((d%3n===0n)===(k%2===1),"ternary parity");
    if(k%2===0)continue;
    let num=2n*(1n<<BigInt(2*q))-(1n<<BigInt(2*(q-a)))-(1n<<BigInt(2*(q-b)));
    let den=2n*d*(1n<<BigInt(2*q-k));
    let m=v2(num)-v2(den);
    assert(m===-(Math.abs(a-b)+1)&&m<0&&m%2===0,"dyadic cosine");
    pair++;
  }
  for(let m=2;m<=80;m+=2)for(let n=2;n<=m;n+=2)for(let p=2;p<=n;p+=2){
    let a=[0,1-m-n-p,-2*m,-2*n,-2*p];let min=Math.min(...a);
    assert(a.filter(x=>x===min).length===1,"Gram minimum");gram++;
  }
  for(let a=0;a<=80;a++)for(let b=0;b<a;b++){
    assert(v2((1n<<BigInt(2*a))-(1n<<BigInt(2*b)))===2*b,"difference parity");diff++;
  }
  for(let x=0;x<3;x++)for(let y=0;y<3;y++)if(x||y){
    let Q=(a,b)=>((a*a+b*b)%3+3)%3;
    assert(Q(-y,x)===Q(x,y)&&Q(x-y,y+x)===(3-Q(x,y))%3&&Q(x+y,y-x)===(3-Q(x,y))%3,"orthogonal residue");residue++;
  }
  for(let r=0;r<=9;r++)for(let d=0;d<=2;d++){if(r+d>=11)assert(r===9&&d===2,"budget");budget++}
  for(let b=0;b<=80;b++){let k=1n<<BigInt(b+1);assert((k-1n)**2n<k*k-1n&&k*k-1n<k*k,"square gap");squares++}
  return {scope:"exact bounded arithmetic replay, not kernel receipt",cosine_pairs:pair,sorted_gram_triples:gram,power_difference_checks:diff,nonzero_F3_directions:residue,budget_checks:budget,square_gap_checks:squares,failures:0};
};
console.log(JSON.stringify(replay(), null, 2));
