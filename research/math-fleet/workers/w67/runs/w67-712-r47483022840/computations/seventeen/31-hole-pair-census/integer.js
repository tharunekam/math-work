function C(n,k){if(k<0||k>n)return 0;let b=1;for(let i=1;i<=k;i++)b=b*(n+1-i)/i;return b;}
function J(){let z={};for(let n=4;n<=16;n++){z[n]=[{e:1,a:Array.from({length:n},(_,d)=>(d>=1?C(d-1,2):0)+(d===n-1)),b:C(n,3)+n-C(n-1,2)-2}];}return z;}
function weights(n,k,z,D){return {e:z.e*C(n-3,k-3),b:z.b*C(n,k),a:Array.from({length:D+1},(_,d)=>z.a.reduce((s,v,j)=>s+v*C(d,j)*C(n-1-d,k-1-j),0))};}