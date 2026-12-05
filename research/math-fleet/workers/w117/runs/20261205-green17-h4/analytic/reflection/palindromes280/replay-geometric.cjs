'use strict';
const fs=require('node:fs'),{createHash}=require('node:crypto');
function input280(){const raw=[],cl=[],ids=[],seen=new Set();for(const [k,sign] of [[3,-1],[17,1]])for(let d=1;(k-1)*d<280;d++)for(let a=0;a+(k-1)*d<280;a++){const p=Array.from({length:k},(_,j)=>sign*(a+j*d+1));raw.push(p);const q=[...new Set(p.map(l=>Math.sign(l)*Math.min(Math.abs(l),281-Math.abs(l))))].sort((a,b)=>a-b);const h=q.join(',');if(!seen.has(h)){cl.push(q);ids.push(raw.length);seen.add(h)}}return {raw,cl,ids}}
function hitTree(cl){
 const bits=Array.from({length:140},(_,i)=>1n<<BigInt(i)),idx=new Map(bits.map((v,i)=>[v,i])),single=bits.map(()=>0n),pair=bits.map(()=>bits.map(()=>0n)),pos=[];
 for(const c of cl){if(c[0]>0){pos.push(c.reduce((m,l)=>m|bits[l-1],0n));continue}const x=c.map(l=>-l-1);
 if(x.length===2){single[x[0]]|=bits[x[1]];single[x[1]]|=bits[x[0]]}else if(x.length===3){for(let i=0;i<3;i++){let a=x[i],b=x[(i+1)%3],d=x[(i+2)%3];pair[a][b]|=bits[d];pair[b][a]|=bits[d]}}else throw Error('unexpected negative arity')}
 const action=[];let leaves=0,depth=0;
 function explore(rs,blocked,open){depth=Math.max(depth,rs.length);let best=18,which=-1,options;for(const i of open){let v=pos[i]&~blocked,h=v,n=0;while(h&&n<best){h&=h-1n;n++}if(n<best){best=n;which=i;options=v;if(!n)break}}
 if(which<0)throw Error('satisfying representative set '+rs.join(','));if(best===0){leaves++;action.push(-which-1);return}action.push(which);
 while(options){const k=options&-options,i=idx.get(k);options-=k;let next=blocked|single[i];for(const j of rs)next|=pair[i][j];explore([...rs,i],next,open.filter(e=>(k&pos[e])===0n));blocked|=k}
 }
 explore([],0n,pos.map((_,i)=>i));return {action,leaves,depth}
}
function audit(actions){const bits=Array.from({length:140},(_,i)=>1n<<BigInt(i)),idx=new Map(bits.map((v,i)=>[v,i])),bit=z=>bits[Math.min(z,279-z)],pos=[],seen=new Set(),single=bits.map(()=>0n),pair=bits.map(()=>bits.map(()=>0n));
 for(let d=1;16*d<280;d++)for(let a=0;a+16*d<280;a++){let m=0n;for(let t=0;t<17;t++)m|=bit(a+t*d);if(!seen.has(m)){seen.add(m);pos.push(m)}}
 function completions(x,y){if(x===y)return [];const a=Math.min(x,y),b=Math.max(x,y);return [2*a-b,2*b-a,...((a+b)%2===0?[(a+b)/2]:[])].filter(z=>z>=0&&z<280)}
 for(let i=0;i<140;i++){let p=[i,279-i];for(const z of completions(...p))single[i]|=bit(z);for(let j=i+1;j<140;j++){for(const a of p)for(const b of [j,279-j])for(const z of completions(a,b))pair[i][j]|=bit(z);pair[j][i]=pair[i][j]}}
 for(let i=0;i<140;i++)for(let j=0;j<140;j++)if(single[i]&bits[j])single[j]|=bits[i];let cursor=0,closed=0;
 function visit(rs,off){if(cursor>=actions.length)throw Error('short tape');const tag=actions[cursor++],row=pos[tag<0?-1-tag:tag];if(!row||rs.some(j=>!!(row&bits[j])))throw Error('invalid selected progression');let options=row&~off;if((tag<0)!==(options===0n))throw Error('invalid terminal');if(tag<0){closed++;return}while(options){const k=options&-options,i=idx.get(k);options-=k;let next=off|single[i];for(const j of rs)next|=pair[i][j];if((next&k)!==0n)throw Error('invalid positive branch');visit([i,...rs],next);off|=k}}
 visit([],0n);if(cursor!==actions.length)throw Error('unused tape');return{words:cursor,closed,positiveGeometries:pos.length}
}
const {raw,cl}=input280();const res=hitTree(cl);const check=audit(res.action);const b=Buffer.alloc(2*res.action.length);res.action.forEach((v,i)=>b.writeInt16LE(v,2*i));const hash=createHash('sha256').update(b).digest('hex');const got={sourceRows:raw.length,folded:cl.length,depth:res.depth,...check,tapeBytes:b.length,tapeSHA256:hash};const reference=JSON.parse(fs.readFileSync(__dirname+'/native-receipt.json'));for(const [k,v] of Object.entries(got))if(v!==reference[k])throw Error(k);if(process.argv[2])fs.writeFileSync(process.argv[2],b);console.log(JSON.stringify(got));
