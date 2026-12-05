import {readFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {geometry} from './two-native-waves.mjs';
const [geometryPath,prepared,certificate]=process.argv.slice(2);
if(!certificate)throw Error('Usage: node verify-two-signed-lines.mjs GEOMETRY45 PREPARED CLAUSE_JSON');
const sha=b=>createHash('sha256').update(b).digest('hex'),raw=readFileSync(geometryPath);
const need=(p,s)=>{if(!p)throw Error(s);};
need(sha(raw)==='027f47481fc32adb7073733ff0e740df1432c302a331fbac08e132672e04a323','original physical geometry');
const r=JSON.parse(readFileSync(certificate)),g=geometry(raw),{N,add,sub,rep,opp}=g;
need(r.primary_template===1861&&JSON.stringify(r.condition)==='[1297,1834]','scope');
const h=readFileSync(join(prepared,'first-1861.tsv'),'utf8').trim().split(/\r?\n/).map(l=>l.split(/\s+/).map(Number));
const flags=readFileSync(join(prepared,'flags-1861.bin'));
need(sha(flags)==='12bf06ccbd2db814dd29575c1b8660ad047d79454fb694ecf09b554985cbf5d7'&&sha(flags)===r.prior_flags,'physical prerequisites');
const T=Int16Array.from(g.D);
for(const [d,t]of [...h,...r.conditional_false_pair])for(const a of [d,rep[add(d,t)],rep[sub(d,t)]]){need(T[a]<0||T[a]===t,'incompatible ledger');T[a]=T[opp[a]]=t;}
need(h.some(([d,t])=>d===1297&&t===1834),'primary hypothesis');
const e=r.proof.edges[0],w=e.component,[d,t]=w.pencil,L=[0,d,sub(t,d)],[first,last]=w.required_pair;
need(r.proof.edges.length===1&&e.kind===1&&JSON.stringify(e.pencil)===JSON.stringify(w.pencil)&&T[d]===t&&new Set(L).size===3,'actual common geometric line');
need(w.events.every(q=>q[2]===0||q[2]===3),'uses signed lines only');
const f=r.fragment,b=r.shift,inside=x=>flags[f*N+x];
need(inside(r.positive)===1&&inside(r.exterior)===2,'opposite known physical memberships');
need(add(r.positive,b)===first&&add(r.exterior,b)===last&&[first,last].every(x=>!L.includes(x)),'endpoints on the translated component');
need(L.filter(x=>inside(sub(x,b))===1).length>=2,'the translated fragment contains this line');
const parent=new Map();function root(x){while(parent.has(x))x=parent.get(x);return x;}
for(const [x,y,k,a]of w.events){
 need(x!==y&&!L.includes(x)&&!L.includes(y)&&root(x)!==root(y),'distinct off-line points joining different components');
 if(k===0)need(L.includes(a),'pencil-line antecedent');
 else need(a!==x&&!L.includes(a)&&root(a)===root(x),'pair already in the same component');
 need(T[rep[sub(x,a)]]===add(x,add(a,y)),'actual signed third point');
 parent.set(root(x),root(y));
}
need(root(first)===root(last),'forced positive and exterior are linked');
console.log(JSON.stringify({row:r.expected_secondary_row,joins:w.events.length,clause:r.conditional_false_pair,physical_points:[r.positive,r.exterior],verified:true}));
