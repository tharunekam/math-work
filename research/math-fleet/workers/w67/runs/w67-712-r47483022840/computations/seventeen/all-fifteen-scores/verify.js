function histograms(){
 const out=[],counts=Array(17).fill(0);
 function walk(d,n,a,k){if(n<0||a<0||k>4)return;if(d===17){if(n===0&&a===0)out.push({k,counts:counts.slice()});return;}
 const eps=(d-5)*(d-6)/2;
 for(let c=0;c<=n&&c*d<=a&&k+c*eps<=4;c++){counts[d]=c;walk(d+1,n-c,a-c*d,k+c*eps);}counts[d]=0;}
 walk(0,17,100,0);return out;
}
function verify(){const hist=histograms();if(hist.length!==14)throw Error('histogram count');
 const output=[];for(const {k,counts} of hist){const degrees=counts.flatMap((m,d)=>Array(m).fill(d));
 const maxByB=[];for(let b=0;b<=3;b++){let mx=-1;for(const d of new Set(degrees)){let other=degrees.slice();other.splice(other.indexOf(d),1);other.sort((a,c)=>a-c);let incoming=16-d-b;if(incoming<0)continue;let minFork=d*(d-1)/2+other.slice(0,incoming).reduce((s,q)=>s+q-1,0);
 for(let p=70;p<=80-d;p++)mx=Math.max(mx,Math.min(120-p-minFork,p-(62+k)));}
 maxByB.push(mx);}
 if(maxByB[0]>=0||maxByB[1]>=0||maxByB[2]>1||maxByB[3]>5)throw Error('blank or hole threshold');
 output.push({k,counts:counts.slice(3,9),hmax:maxByB});}
 return output;}

if(require.main===module)console.log(JSON.stringify(verify(),null,2));