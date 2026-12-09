function replay(){
 const assert=(c,m="assertion")=>{if(!c)throw Error(m)};
 const f=p=>{p=BigInt(p);let t=p*p,y=504n*t+1n;return [p,y,252n*t+1n,336n*t+1n,1008n*t+1n,12n*p-1n,12n*p+1n,1008n*t+11n,452n*y*y+51n,452n*y*y+49n]};
 const z=(l,p)=>f(p).flatMap((v,i)=>v%BigInt(l)===0n?[i]:[]);
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(let p=1;p<113;p++)assert(z(113,p).filter(i=>i>=3&&i<=7).length<=1);
 const five_lifts={};for(let p of [2,3]){const t=[];for(let q=p;q<25;q+=5)t.push([q,z(25,q).includes(3),z(25,q).includes(p===2?6:5)]);assert(t.filter(r=>r[1]).length===1&&t.filter(r=>r[2]).length===1&&!t.some(r=>r[1]&&r[2]));five_lifts[p]=t}
 const cube_square_parameters={};for(let C of [336,1008]){const rows=[];for(let P=1;P<=C+2;P++){const val=BigInt(C)*BigInt(P)**2n+1n;let x=BigInt(Math.round(Math.cbrt(Number(val))));if(x**3n===val&&BigInt(C)%(x-1n)===0n)rows.push([Number(x-1n),P])}assert(rows.length===0);cube_square_parameters[C]=rows}
 const profile_rows=[];let all_pairs=0,compatible_pairs=0,weighted_prime_cases=0,semiprime_core_pairs=0,weighted_semiprime_cases=0;
 const triples=[];for(let x=2;x<=575;x++)for(let y=2;x*y*2<=1150;y++)for(let zz=2;x*y*zz<=1150;zz++)triples.push([x-1,y-1,zz-1]);
 assert(triples.length===13614);for(let a=1;a<=4;a++)for(let b=1;b<=4;b++)for(let c=0;c<=3;c++)if(8*(a+1)*(b+1)*(c+2)<=167){let k=0,w=0;for(let [x,y,zz] of triples){if(Math.min(a,x)>1||c* (zz-1)>0)continue;k++;let ways=0;for(let s5 of [0,1])for(let s11 of [0,1])for(let s17 of [13,15])for(let s7 of y===1?[0]:[1,2])for(let s113 of zz===1?[0]:[1,2,3])ways++;w+=ways}profile_rows.push([a,b,c,k,w]);all_pairs+=triples.length;compatible_pairs+=k;weighted_prime_cases+=w;if(a===1&&b===1&&c===0){semiprime_core_pairs=k;weighted_semiprime_cases=2*w}}
 assert(profile_rows.length===13);
 const extra=[[173,15,3],[179,52,4]];for(let [l,p,i] of extra)assert(equal(z(l,p),[i])&&!z(l*l,p).includes(i));
 const base=[[2,1,[]],[3,1,[9]],[7,1,[]],[11,3,[3]],[11,5,[4]],[13,3,[1]],[17,1,[]],[17,4,[]],[19,1,[]],[113,38,[4]],[113,66,[5]],[113,47,[6]],[113,8,[7]],[113,1,[]]];for(let [l,p,s] of base)assert(equal(z(l,p),s));
 for(let [l,p,s] of [[7,3,[5]],[7,4,[6]],[5,2,[3,6]],[5,3,[3,5]]])assert(equal(z(l,p),s));
 assert(!z(169,3).includes(1)&&!z(9,1).includes(9));
 assert(equal([1,4].map(p=>Number((f(p)[8]+1n)%17n)),[13,15]));
 for(let [p,l] of [[1,8],[1,9],[2,5],[3,7],[3,11],[5,11],[3,13]])assert((f(p)[8]+1n)%BigInt(l)===0n);
 for(let [l,a,b] of [[19,4,10],[5,3,3]]){for(let x=0;x<l;x++)assert((x**4+a*x*x+b)%l!==0);for(let u=0;u<l;u++)for(let v=0;v<l;v++)for(let w=0;w<l;w++)assert(!((v+w-u*u-a)%l===0&&u*(w-v)%l===0&&(v*w-b)%l===0))}
 return {cube_square_parameters,five_lifts,profile_rows,all_pairs,compatible_pairs,excluded_pairs:all_pairs-compatible_pairs,weighted_prime_cases,semiprime_core_pairs,weighted_semiprime_cases,total_weighted:weighted_prime_cases+weighted_semiprime_cases,extra,base}
}
console.log(JSON.stringify(replay()));
