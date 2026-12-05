"use strict";
// Exhaust all subsets of the indicated finite abelian groups.
// A group element is encoded in a fixed mixed radix; the group law is digitwise.
function verify(moduli) {
  const Q=moduli.reduce((a,b)=>a*b,1), power=1<<Q;
  const plus=Array.from({length:Q},()=>new Uint8Array(Q));
  for(let i=0;i<Q;i++)for(let j=0;j<Q;j++){
    let a=i,b=j,base=1,k=0;
    for(const m of moduli){k+=base*((a%m+b%m)%m);a=Math.floor(a/m);b=Math.floor(b/m);base*=m;}
    plus[i][j]=k;
  }
  const pairRows=[],triples=Array.from({length:Q},()=>[]);
  for(let a=0;a<Q;a++)for(let b=a+1;b<Q;b++){
    pairRows.push([(1<<a)|(1<<b),plus[a][b]]);
    for(let c=b+1;c<Q;c++)triples[plus[plus[a][b]][c]].push((1<<a)|(1<<b)|(1<<c));
  }
  const forbidden=new Uint8Array(power);
  for(const color of triples)for(let i=0;i<color.length;i++)for(let j=0;j<i;j++)
    if(!(color[i]&color[j]))forbidden[color[i]|color[j]]=1;
  for(let bit=1;bit<power;bit*=2)for(let s=0;s<power;s++)if(s&bit)forbidden[s]|=forbidden[s^bit];
  let count=0,max=0,largestTriple=0,largestNonstar=0,active=0;
  const pop=n=>{let z=0;while(n){n&=n-1;z++;}return z;};
  for(let S=0;S<power;S++)if(!forbidden[S]) {
    count++;const n=pop(S);max=Math.max(max,n);
    const rc=new Uint8Array(Q),support=new Uint32Array(Q);
    for(const [p,z] of pairRows)if((p&S)===p){rc[z]++;support[z]|=p;}
    let picked=0,mass=0;
    for(let z=0;z<Q;z++)if(rc[z]>=5){
      if(picked&support[z])throw Error("popular pair support is reused");
      picked|=support[z];mass+=rc[z];
    }
    if(2*mass>n)throw Error("popular mass");
    let heavy=0;
    for(const cs of triples){
      let central=S,k=0;for(const row of cs)if((row&S)===row){central&=row;k++;}
      largestTriple=Math.max(largestTriple,k);
      if(!central)largestNonstar=Math.max(largestNonstar,k);
      if(k>=8){if(!central)throw Error("large nonstar");heavy+=k;active++;}
    }
    if(2*heavy>n*n || n*(n-1)*(n-2)>42*Q+3*n*n)throw Error("finite group bound");
  }
  return {moduli,Q,subsets:power,weakSets:count,maxWeakCardinality:max,largestTriple,
    largestNonstar,largeStarColors:active};
}
for(const m of [[8],[2,2,2],[3,3],[12],[4,4],[2,2,2,2],[16],[17]])
  console.log(JSON.stringify(verify(m)));

function sharpStar(m) {
  const b=9n,E=[];
  for(let j=0;j<m;j++){const a=b**BigInt(j);E.push(a,-a);}
  const pairs=new Map(),triples=new Map();
  for(let i=0;i<E.length;i++)for(let j=i+1;j<E.length;j++){
    const v=E[i]+E[j];pairs.set(v,(pairs.get(v)||0)+1);
    for(let k=j+1;k<E.length;k++){
      const z=v+E[k], rows=triples.get(z)||[];
      const mask=(1n<<BigInt(i))|(1n<<BigInt(j))|(1n<<BigInt(k));
      if(rows.some(v=>(v&mask)===0n))throw Error("six distinct collision in signed basis");
      rows.push(mask);triples.set(z,rows);
    }
  }
  let heavy=0;for(const rs of triples.values())if(rs.length>=8)heavy+=rs.length;
  if(pairs.get(0n)!==m || heavy!==2*m*(m-1))throw Error("sharp stars");
  const n=2*m;return {n,heavy,quadraticUpper:n*n/2,uniquePopularPairSum:"0"};
}
console.log(JSON.stringify(sharpStar(24)));
