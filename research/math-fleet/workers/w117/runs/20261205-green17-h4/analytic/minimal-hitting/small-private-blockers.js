function blockers(x,budget){
 const all=[];for(let d=1;d<=17;d++)for(let j=0;j<17;j++){const a=x-j*d;if(a<0||a+16*d>=278)continue;all.push(Array.from({length:17},(_,t)=>a+t*d).filter(z=>z!==x))}
 const full=(1n<<BigInt(all.length))-1n, cover=Array(278).fill(0n);for(let i=0;i<all.length;i++)for(const v of all[i])cover[v]|=1n<<BigInt(i);
 const selected=[],seen=new Set(),answers=new Map(),little=Array.from({length:256},(_,z)=>z.toString(2).replace(/0/g,'').length);
 function pop(z){let ans=0;while(z){ans+=little[Number(z&255n)];z>>=8n}return ans}
 const order=all.map((r,i)=>[i,r.reduce((s,x)=>s+pop(cover[x]),0)]).sort((a,b)=>a[1]-b[1]).map(z=>z[0]);const examples=[];let visited=0;
 function free(v){if(v===x||selected.includes(v))return false;const all=[x,...selected];for(let i=0;i<all.length;i++)for(let j=0;j<i;j++)if(2*v===all[i]+all[j]||2*all[i]===v+all[j]||2*all[j]===v+all[i])return false;return true}
 function dfs(uncovered){visited++;if(!uncovered){const result=[...selected].sort((a,b)=>a-b),key=result.join(',');if(answers.has(key))return;for(let j=0;j<result.length;j++){let scan=0n;for(let i=0;i<result.length;i++)if(i!==j)scan|=cover[result[i]];if(scan===full)return}answers.set(key,result);return}
 const left=budget-selected.length;if(!left)return;const key=selected.slice().sort((a,b)=>a-b).join(',');if(seen.has(key))return;seen.add(key);
 let row;for(const i of order)if((uncovered>>BigInt(i))&1n){row=all[i];break}
 for(const v of row){const next=uncovered&~cover[v];if(left===1&&next)continue;if(!free(v))continue;selected.push(v);dfs(next);selected.pop()}
 }
 dfs(full);return {x,affectedRows:all.length,budget,visited,solutions:Array.from(answers.values())}
}
const fs=require("node:fs"),out=[];
for(let x=0;x<139;x++)for(const blocking of blockers(x,5).solutions){out.push([x,blocking]);out.push([277-x,blocking.map(y=>277-y).sort((a,b)=>a-b)]);}
out.sort((a,b)=>a[0]-b[0]||a[1].join().localeCompare(b[1].join()));fs.writeFileSync(process.argv[2],JSON.stringify(out)+"\n");console.log(JSON.stringify({distinctClauses:new Set(out.map(([x,b])=>[x,...b].sort((a,b)=>a-b).join(','))).size,clauses:out.length}));
