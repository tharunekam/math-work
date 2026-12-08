import assert from 'node:assert/strict';
function field9() {
 const p=9,plus=(x,y)=>(x%3+y%3)%3+3*((Math.floor(x/3)+Math.floor(y/3))%3),
 neg=x=>(3-x%3)%3+3*((3-Math.floor(x/3))%3),
 mul=(x,y)=>((x%3*(y%3)+2*Math.floor(x/3)*Math.floor(y/3))%3)+3*((x%3*Math.floor(y/3)+y%3*Math.floor(x/3))%3),
 inv=Array.from({length:9},(_,x)=>Array.from({length:9},(_,y)=>y).find(y=>mul(x,y)===1)||0),
 sub=(x,y)=>plus(x,neg(y)), norm=x=>mul(mul(x,x),mul(x,x));
 return {p,plus,neg,mul,inv,sub,norm}
}

function richSix(){const {sub,norm}=field9(),edges=[];
for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)if(norm(sub(i,j))===2)edges.push([i,j]);
let ext={},freq={},occupied=9;for(let code=0;code<5**9;code++){let m=code,sites=0;const sizes=[];for(let i=0;i<9;i++){const s=m%5;m=(m-s)/5;sites+=s;sizes.push(s)}
if(edges.some(([i,j])=>sizes[i]===4&&sizes[j]===4))continue;
if(edges.reduce((u,[i,j])=>u+sizes[i]*sizes[j],0)<=6*sites)continue;
const key=sizes.slice().sort().join('');freq[key]=1+(freq[key]||0);occupied=Math.min(occupied,sizes.filter(Boolean).length);
let d=0;for(let i=0;i<9;i++)if(sizes[i]===4)d=Math.max(d,edges.filter(([u,v])=>u===i&&sizes[v]===3||v===i&&sizes[u]===3).length);
ext[d]=1+(ext[d]||0)}return {freq,ext,occupied}}
function q3gram(){const vals=[[3,0],[9,0],[2,0],[2,1],[2,-1],[5,0],[5,2],[5,-2],[1,0],[4,0],[4,2],[4,-2],[4,1],[4,-1]],
add=(x,y)=>[x[0]+y[0],x[1]+y[1]],sub=(x,y)=>[x[0]-y[0],x[1]-y[1]],mult=(x,y)=>[x[0]*y[0]+3*x[1]*y[1],x[0]*y[1]+x[1]*y[0]],tw=x=>add(x,x),cum=(a,b,c)=>mult(mult(a,b),c),z=x=>x[0]===0&&x[1]===0;
const hist=[];for(let h=0;h<vals.length;h++){let rows=[];const d=tw(vals[h]);for(let i=0;i<14;i++)for(let j=i;j<14;j++)for(let k=j;k<14;k++){const a=sub(d,vals[i]),b=sub(d,vals[j]),c=sub(d,vals[k]);let s=add(cum(d,d,d),tw(cum(a,b,c)));s=sub(s,add(add(cum(d,a,a),cum(d,b,b)),cum(d,c,c)));if(z(s))rows.push([i,j,k])}hist.push(rows)}return {vals,hist}}
const census=richSix(),gram=q3gram();assert.deepEqual(census.ext,{3:108,4:213});assert.equal(census.occupied,9);assert.deepEqual(gram.hist[5],[]);assert.deepEqual(gram.hist[9],[]);console.log(JSON.stringify({census,scaled_squared_length_basis_1_sqrt3:gram.vals,gram_triples_per_target:gram.hist.map(r=>r.length),triples_checked_per_target:560},null,2));

