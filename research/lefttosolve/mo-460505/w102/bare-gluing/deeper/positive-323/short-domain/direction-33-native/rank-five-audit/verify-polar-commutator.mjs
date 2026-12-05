function distinguish(){
 const add=(a,b)=>((a%3+b%3)%3)+3*((Math.floor(a/3)%3+Math.floor(b/3)%3)%3)+9*((Math.floor(a/9)+Math.floor(b/9))%3), mul=(a,b)=>{const z=[0,0,0,0,0];for(let i=0;i<3;i++)for(let j=0;j<3;j++)z[i+j]+=(Math.floor(a/3**i)%3)*(Math.floor(b/3**j)%3);for(let d=4;d>=3;d--){z[d-2]+=z[d];z[d-3]+=z[d];}return z[0]%3+3*(z[1]%3)+9*(z[2]%3);},cube=x=>mul(x,mul(x,x)),ninth=x=>cube(cube(x)),tr=x=>add(x,add(cube(x),ninth(x))),L=(u,x)=>add(mul(u,cube(x)),ninth(mul(u,x))),T=(u,x)=>{const t=L(u,x);return mul(2,add(t,tr(t)));}, v=[1,3,9],digits=x=>[x%3,Math.floor(x/3)%3,Math.floor(x/9)],mat=u=>{const w=v.map(x=>digits(T(u,x)));return v.map((_,j)=>w.map(a=>a[j]));};
 const x=T(3,T(9,1)),y=T(9,T(3,1));return{basis:'1,a,a² with a³=a+1',normalized_on_a:mat(3),normalized_on_a_squared:mat(9),left_at_1:digits(x),right_at_1:digits(y),intermediate_a_at_one:digits(T(3,1)),intermediate_a_squared_at_one:digits(T(9,1))};
}
const r=distinguish(),A=r.normalized_on_a,B=r.normalized_on_a_squared;
const mul=(a,b)=>a.map(row=>b[0].map((_,j)=>row.reduce((s,x,k)=>s+x*b[k][j],0)%3));
const imageOfAlpha=M=>M.map(row=>row[1]);const left=imageOfAlpha(mul(A,B)),right=imageOfAlpha(mul(B,A));
if(String(left)!=='0,1,0'||String(right)!=='2,1,0')throw Error('Polar commutator differs');
console.log(JSON.stringify({basis:r.basis,A,B,AB_alpha:left,BA_alpha:right}));
