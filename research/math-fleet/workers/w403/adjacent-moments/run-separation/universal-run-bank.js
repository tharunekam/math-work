function gcd(a,b){if(a<0n)a=-a;while(b){const t=a%b;a=b;b=t}return a}
function inverse(a,m){let x=m,y=a%m,u=0n,v=1n;while(y){const h=x/y;[x,y]=[y,x-h*y];[u,v]=[v,u-h*v]}return (u%m+m)%m}
function count(x){let s=0;while(x){x&=x-1n;s++}return s}
function bankProof(a,k){
 const B=1n<<BigInt(k),T=B*B,X=1n<<BigInt(a),D0=3n*(B-1n)**2n*(B+1n);
 let v=-16n*(B-1n)**2n*(B+1n)+18n*X*(B*B-1n)-3n*X*X*(B-1n)-9n*X*X*(B+1n);
 const g=gcd(v,D0),D=D0/g;v/=g;
 const inv=inverse(D,T),mask=T-1n;
 let ones=0,pos=0,q=1,tested=0;
 for(let block=0;block<16000;block++){
   if(-D<v&&v<0n&&ones>=Math.ceil((pos-a)/k)+2*k+4)return {blocks:block,tested,margin:ones-Math.ceil((pos-a)/k)};
   const d=(v*inv)&mask;
   while(a+q*k<=pos+2*k){
     const n=a+q*k-pos;if(n<0)throw Error("skipped prefix");
     const prefix=ones+count(d&((1n<<BigInt(n))-1n));if(prefix<q)return {failed:q,ones:prefix};
     q++;tested++;
   }
   ones+=count(d);pos+=2*k;v=(v-D*d)/T;
 }
 throw Error("bank not reached");
}

const rows=[];
for(let k=3;k<128;k++){
  const cap=12*k+100;
  let n=0,latest=0,min=Infinity;const fail=[];
  for(let a=2;a<cap;a++){
    const z=bankProof(a,k);
    if(z.failed!==undefined)fail.push([a,z]);
    else {n+=z.tested;latest=Math.max(latest,z.blocks);min=Math.min(min,z.margin)}
  }
  rows.push({k,cutoff_a:cap,checked_initial_lengths:cap-2,checked_prefixes:n,
    latest_stopping_block:latest,minimum_final_margin:min,fail});
}
process.stdout.write(JSON.stringify(rows,null,2)+"\n");
