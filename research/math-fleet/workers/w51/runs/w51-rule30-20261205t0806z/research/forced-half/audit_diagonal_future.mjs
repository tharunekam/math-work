function parity(n){let p=0;while(n){p^=1;n&=n-1}return p}
function move(C,B,bit,wall,t){let mask=2**t-1,v=B;for(let d=1;d<t;d*=2)v^=v<<d;v=(v^(bit?mask:0))&mask;return [2*v+bit,2*(v|C)+(wall|bit)]}
const rows=[];for(let k=1;k<=9;k++){let N=2**k,total=0;for(let u=0;u<N;u++)for(let w=0;w<N;w++){let x=u,C=0,B=0;for(let t=0;t<k+5;t++){const wall=t<k?(w>>t&1):(u+3*w+t)%2,bit=(u>>t&1)^parity(B);if(bit!==(x&1))throw Error("incorrect predicted observation");[C,B]=move(C,B,bit,wall,t);x=(x>>>1)^(x|(x<<1)|wall);total++}}rows.push({width:k,observations:total})}
console.log(JSON.stringify({rows,total_observations:rows.reduce((a,r)=>a+r.observations,0)},null,2));
