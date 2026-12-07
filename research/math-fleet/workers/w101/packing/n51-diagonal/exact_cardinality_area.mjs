// Enumerate every fixed-packet-size, square-area subset of the allowed inventory. The two largest short sides must fit in at least one coordinate direction. Use side-specific area/count buckets and check that necessary bound inside each half and for the joined halves.
function cardinalArea(allowed,side,number){const ks=[];for(let m=BigInt("0x"+allowed),k=1;m;k++,m>>=1n)if(m&1n&&k+1<=side)ks.push(k);
 const total=side*side,mid=ks.length>>1;function half(v){let a=[[0,0n,0,0]];for(let k of v){let n=a.length;for(let i=0;i<n;i++){let [w,m,c,hi]=a[i];const z=w+k*(k+1);if(c<number&&z<=total&&k+hi<=side)a.push([z,m|1n<<BigInt(k-1),c+1,k]);}}return a;}
 let left=half(ks.slice(0,mid)),right=half(ks.slice(mid)),buckets=new Map;
 for(let [w,m,c,hi]of right){let k=c*(total+1)+w;if(!buckets.has(k))buckets.set(k,[]);buckets.get(k).push([m,hi]);}
 const output=[];for(let[w,m,c,hi]of left){let k=(number-c)*(total+1)+total-w;for(let [z,hj]of buckets.get(k)||[])if(hi+hj<=side)output.push((m|z).toString(16));}return output;}
export {cardinalArea};
