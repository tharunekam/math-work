// A square inventory can use only tiles fitting inside it. The two largest short sides must sum to at most the square side, since their rectangles must be disjoint in at least one axis.
// Build area subsets on each half, keeping disjoint-pair feasibility. The independent full-line relaxation checks attainable scan cardinalities, the semiperimeter sum, and that each of the two possible side lengths of every tile occurs in a complete scan.
function sideMasks(allowed,side){let ks=[];for(let z=BigInt('0x'+allowed),k=1;z;z>>=1n,k++)if(z&1n&&k+1<=side)ks.push(k);const limit=side*side,tot=[];
 function half(kk){let a=[[0,0n,0,0,0]];for(let k of kk){let l=a.length;for(let i=0;i<l;i++){let [w,m,c,h,j]=a[i];let ww=w+k*(k+1);if(ww<=limit&&k+h<=side)a.push([ww,m|1n<<BigInt(k-1),c+1,k,h]);}}return a;}
 const mid=ks.length>>1,A=half(ks.slice(0,mid)),B=half(ks.slice(mid)),bucket=new Map;
 for(let x of B){if(!bucket.has(x[0]))bucket.set(x[0],[]);bucket.get(x[0]).push(x);}
 for(let [w,m,c,k] of A)for(let [,z,l,h] of bucket.get(limit-w)||[]){if(c+l>=7&&k+h<=side)tot.push((m|z).toString(16));}
 return tot;
}
function globalLines(side,h,requireDifferentCounts=true){let ks=[];for(let z=BigInt('0x'+h),k=1;z;z>>=1n,k++)if(z&1n)ks.push(k);const n=ks.length,bound=(1n<<BigInt(side+1))-1n,c=Array(n+1).fill(0n);c[0]=1n;let used=0,sum=0;const acc=[1n];for(let k of ks){const v=BigInt(k);for(let t=used;t>=0;t--)c[t+1]|=((c[t]<<v)|(c[t]<<(v+1n)))&bound;used++;sum+=2*k+1;let d=acc.at(-1);acc.push((d|d<<v|d<<(v+1n))&bound);}
 let mi=n+1,ma=-1,goal=1n<<BigInt(side);for(let t=1;t<=n;t++)if(c[t]&goal){mi=Math.min(mi,t);ma=Math.max(ma,t);}
 if(mi>ma||requireDifferentCounts&&mi===ma||2*mi*side>sum||sum>2*ma*side)return false;
 let rev=goal;for(let i=n-1;i>=0;i--){let k=BigInt(ks[i]);if(!(acc[i]&(rev>>k))||!(acc[i]&(rev>>(k+1n))))return false;rev|=(rev>>k)|(rev>>(k+1n));}
 return true;
}
export {sideMasks,globalLines};
