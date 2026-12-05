function exhaustive(w,R){
 const N=w+R+1,size=1<<N,m=(1n<<BigInt(N))-1n;
 const card=new Uint8Array(size),sums=new Uint16Array(size);
 for(let x=1;x<size;x++){const b=x&-x;card[x]=1+card[x-b];sums[x]=31-Math.clz32(b)+sums[x-b];}
 const coef1=[1n],coef3=[1n];
 for(let j=1;j<=N;j++){coef1[j]=coef1[j-1]*BigInt(j);coef3[j]=coef3[j-1]*BigInt(j+2);}
 function value(x,cs){let v=0n;for(let u=x;u;u=(u-1)&x){
    const j=card[u];v+=cs[j]<<BigInt(R*(j-1)+sums[u]);}return Number(v&m);}
 const inverse=new Int32Array(size).fill(-1);
 for(let x=0;x<size;x++){const y=value(x,coef1);if(inverse[y]!==-1)throw Error('ordinary');inverse[y]=x;}
 const mask=(1<<(w-1))-1,scale=1<<R, H=[];
 for(let n=1;n<1<<w;n+=2){const z=inverse[value(n,coef3)], h=(z-3*n)/(4*scale);
    if(!Number.isInteger(h))throw Error('integrality');H.push(h&mask);}
 function val(x){if(!x)throw Error('zero');return 31-Math.clz32(x&-x);}
 let pairs=0;
 for(let i=0;i<H.length;i++)for(let j=0;j<i;j++){if(val(H[i]-H[j])!==val(i-j))throw Error('isometry');pairs++;}
 return {w,R,candidate_ordinary_masks:size,odd_inputs:H.length,distinct_pairs:pairs};
}
function replay(){const rows=[];for(const w of [4,5,6])for(const R of [2,3,4,5])rows.push(exhaustive(w,R));return rows;}
console.log(JSON.stringify(replay(), null, 2));
