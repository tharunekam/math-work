function layerDivisorSearch(base,smin,lo,hi) {
 const stride=2**(smin+1),small=[];for(let p=3;p<=1500;p+=2){if(small.every(q=>p%q!==0))small.push(p);}
 function inv(a,m){let r=a%m,b=m,x=1,y=0;while(b){let z=Math.floor(r/b);[r,b]=[b,r%b];[x,y]=[y,x-z*y];}return (x%m+m)%m;}
 const filters=small.map(p=>[p,(p-inv(stride,p))%p]), hits=[];
 let candidates=0,tests=0;
 for(let start=Math.max(1,Math.ceil((lo-1)/stride));start<=Math.floor((hi-1)/stride);start+=65536){
   const count=Math.min(65536,Math.floor((hi-1)/stride)-start+1),flags=new Uint8Array(count);
   for(const [p,r] of filters){for(let k=(r-start%p+p)%p;k<count;k+=p)if((start+k)*stride+1!==p)flags[k]=1;}
   for(let k=0;k<count;k++){if(flags[k])continue;const q=(start+k)*stride+1;const n=BigInt(q);candidates++;let v=base%n;const bound=n.toString(2).length;
    if(q<90000000){let w=Number(v);for(let j=0;j<=bound;j++){if(w===1)break;if(j>=smin && w===q-1){hits.push([j,q]);break;}w=w*w%q;tests++;}}
    else{for(let j=0;j<=bound;j++){if(v===1n)break;if(j>=smin&&v===n-1n){hits.push([j,q]);break;}v=v*v%n;tests++;}}
   }
 }
 return{lo,hi,smin,candidates,tests,hits};
}
const F=1238926361552897n,P=93461639715357977769163558199606896584051237541638188580280321n;
console.log(JSON.stringify({P:layerDivisorSearch(P,8,2,2**32),x:layerDivisorSearch(10321n,9,2,2**32),F:layerDivisorSearch(F,3,2,2**28)},null,2));
