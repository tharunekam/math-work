const pc=x=>{let z=0;while(x){x&=x-1;z++}return z};
function hist(h){let P=[];function rec(a,s,q,min){let n=16-a.length;if(q>40-2*h||s+n*min> -6)return;if(!n){if(s===-6&&q===40-2*h)P.push(a);return}for(let x=min;x<=3;x++)rec([...a,x],s+x,q+x*x,x)}rec([],0,0,-6);return P}
function atoms(P,h,u){let out=[],arr=[...P];arr.splice(arr.indexOf(u),1);for(let b=1;b<=7;b++)for(let g=0;g<=3-u;g++){let n=9-b-u;if(n<0||n>15)continue;let lo=arr.slice(0,n).reduce((a,b)=>a+b,0),hi=n?arr.slice(-n).reduce((a,b)=>a+b,0):0;for(let l=0;l<=h-2;l++){let w=5*b-17-l-u*(u+1)/2-g;if(g>=16-2*(h-l)&&lo<=w&&w<=hi&&5*b<=34+g-(h-l))out.push([b,g,l]);}}return out}
function count(h){let P0=hist(h),mind=Infinity,mindPair=Infinity,single=0,tri=0,rows=[];let summary={};
for(let p of P0){let Z=[...new Set(p)],all=Object.fromEntries(Z.map(u=>[u,atoms(p,h,u)]));let nP=0;
for(let i=0;i<Z.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){let us=[Z[i],Z[j],Z[k]],other=[...p];if(!us.every(u=>{let z=other.indexOf(u);if(z<0)return false;other.splice(z,1);return true}))continue;let E=40-2*h,limit=h;let prob=[new Map];prob[0].set(0,1n);for(let u of us){let map=new Map;for(let [v,bit] of prob.at(-1))for(let [b,g,l] of all[u]){if((v%8)+g>7)continue;let key=v+8*b+g;map.set(key,((map.get(key)??0n)|(bit<<BigInt(l))));}prob.push(map)}let U=us.reduce((a,b)=>a+b,0),Q=us.reduce((a,b)=>a+b*(b+1)/2,0);let grids=null;function fork(d,n,w){if(n<2*(13-d)||n>39||Math.abs(w)>45)return -1;if(!grids){let dp=new Map([[50,0]]);for(let u of other){let nd=new Map;for(let[key,L]of dp){let m=Math.floor(key/5000),z=key%5000,nn=Math.floor(z/100),ww=z%100;for(let r=0;r<=3;r++){let mm=m+(r<2);if(mm>h)continue;let rk=mm*5000+(nn+r)*100+ww+r*u;let best=L+r*(r-1)/2;if((nd.get(rk)??-1)<best)nd.set(rk,best)}}dp=nd}grids=dp;}let max=-1;for(let a=0;a<=d;a++)max=Math.max(max,grids.get(a*5000+100*n+w+50)??-1);return max}
for(let [v,bit] of prob.at(-1)){let b=Math.floor(v/8),g=v%8,n=27-b-U;for(let l=0;l<2*h+1;l++)if((bit>>BigInt(l))&1n){let w=5*b-51-l-Q-g;for(let d=0;d<=Math.min(h,Math.floor(l/2));d++){let K=l-d;if(K>h||h-K>h)continue;let m0=Math.max(0,2*(13-d)-n);if(m0)continue;
let L=fork(d,n,w);if(L<0)continue;let cap= h-K<=14?17:15;
if(L+d<Math.max(18-2*g,cap-g,10*g-39,27-g-2*(h-K),57-6*h+4*l-2*d-2*g))continue;
mind=Math.min(mind,d);tri++;if(b+h-K>=21){single++;rows.push({us,b,g,l,w,d,p});}}}}
}
}
return{h,histograms:P0.length,mind,tri,single,rows}}

for(let h=9;h<=10;h++) console.log(JSON.stringify(count(h)));
