'use strict';
function pricedRows(universe,target,initial,prefix=[0]) {
 let price=initial.slice(),best=null;const fits=(x,k)=>x*price[1]<price[0]*k**3;function reduced(p,q){let a=p,b=q;while(b)[a,b]=[b,a%b];return[p/a,q/a]}
 const U=[...new Set(universe)].sort((a,b)=>a-b);if(U.some(x=>!Number.isInteger(x)||x<0))throw Error('invalid universe');
 const hi=U.at(-1)*3,tri=new Uint8Array(hi+1),pairs=new Uint8Array(hi+1),old=[],sums=[],answers=[],frontier=Array(target+1).fill(0),tested=Array(target+1).fill(0);let volumePrunes=0,pricePrunes=0;
 function accept(x){for(const a of old)if(tri[2*x+a]||pairs[x+a])return false;for(const s of sums)if(tri[x+s])return false;return !tri[3*x]}
 function insert(x){let t=[],p=[];for(const s of sums){let z=s+x;if(tri[z])throw Error('new duplicate positive triple');tri[z]=1;t.push(z)}for(const a of old){let z=2*x+a;if(tri[z])throw Error('new duplicate repeated triple');tri[z]=1;t.push(z)}
 if(tri[3*x])throw Error('all-three collision');tri[3*x]=1;t.push(3*x);for(const a of old){pairs[x+a]=1;p.push(x+a)}pairs[2*x]=1;p.push(2*x);sums.push(...p);old.push(x);return [t,p]}
 function undo([t,p]){old.pop();for(const z of t)tri[z]=0;for(const z of p)pairs[z]=0;sums.length-=p.length}
 for(const x of prefix){if(!U.includes(x)||old.length&&old.at(-1)>=x||!fits(x,old.length+1)||!accept(x))throw Error('bad prefix');insert(x)}
 function visit(options){let k=old.length;frontier[k]++;if(k===target){let p=0,q=1;for(let i=0;i<k;i++)if(old[i]*q>p*(i+1)**3){p=old[i];q=(i+1)**3}if(p*price[1]<price[0]*q){price=reduced(p,q);best=old.slice();answers.push({price:price.slice(),row:best})}return}const need=target-k,a=[];if(old.some((x,i)=>!fits(x,i+1)))return;for(const x of options){tested[k]++;if(accept(x))a.push(x)}
 if(a.length<need){volumePrunes++;return}for(let j=0;j<need;j++)if(!fits(a[j],k+j+1)){pricePrunes++;return}
 for(let j=0;j+need<=a.length;j++){let x=a[j];if(!fits(x,k+1))break;const s=insert(x);visit(a.slice(j+1));undo(s)}}
 visit(U.filter(x=>x>prefix.at(-1)));return {universe:U,target,prefix,initial,price,best,improvements:answers,frontier,tested,volumePrunes,pricePrunes};
}
if(typeof module!=='undefined'&&require.main===module){let [n,p,q,sites,prefix]=process.argv.slice(2);console.log(JSON.stringify(pricedRows(sites.split(',').map(Number),+n,[+p,+q],prefix?prefix.split(',').map(Number):[0])))}
if(typeof module!=='undefined')module.exports={pricedRows};
