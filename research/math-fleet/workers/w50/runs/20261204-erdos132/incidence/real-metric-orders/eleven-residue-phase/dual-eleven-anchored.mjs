import assert from 'node:assert/strict';
function pruned11(){const p=11,md=n=>(n%11+11)%11,rows=[],stats={calls:0,pruned:0,cliques:0,complete:0};let worst;
for(let bank=1;bank<1024;bank+=2){const palette=Array.from({length:10},(_,i)=>i+1).filter(h=>bank>>(h-1)&1),k=palette.length;if(k>5)continue;
const ok=(x,y)=>{const h=md(x*y);return !!h&&!!(bank>>(h-1)&1)};
const cand=[];for(let i=2;i<11;i++)for(let j=2;j<11;j++)if(ok(i,j)&&ok(i-1,j-1))cand.push([i,j]);
const target=[0,3,6,7,8,11][k],s={calls:0,pruned:0,cliques:0,complete:0};
function go(need,nonlin,cs){s.calls++;if(need===0){s.cliques++;if(k!==5||nonlin)throw Error("violation");s.complete++;return}
if(cs.length<need){s.pruned++;return}
for(let i=0;i<=cs.length-need;i++){const a=cs[i];go(need-1,nonlin||a[0]!==a[1],cs.slice(i+1).filter(b=>ok(a[0]-b[0],a[1]-b[1])))}}
go(target-2,false,cand);rows.push({bank,k,target,...s});for(const z of Object.keys(s))stats[z]+=s[z];if(!worst||s.calls>worst.calls)worst={bank,...s};}
return {rows:rows.length,stats,worst,full:rows.filter(x=>x.complete)}}
const result=pruned11();
assert.equal(result.rows,256);
assert.equal(result.stats.calls,5536);
assert.equal(result.stats.complete,1);
assert.equal(result.full[0].bank,285);
console.log(JSON.stringify(result,null,2));
