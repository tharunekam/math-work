import assert from 'node:assert/strict';
import fs from 'node:fs';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import * as common from '../huff-progressions/smooth-unit-graphs/fifteen-prime-anchor/supported-height-utilities.mjs';
import {threePlan,finishProjection} from '../huff-progressions/smooth-unit-graphs/fifteen-prime-anchor/three-height-projection.mjs';
import {firstSieve} from '../../projective-grids/single-orbit-exponent-sieve.mjs';
import {balancedOrbits} from '../../projective-grids/balanced-pell-orbits.mjs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';

const base='../huff-progressions/smooth-unit-graphs/fifteen-prime-anchor/';
const read=n=>JSON.parse(fs.readFileSync(new URL(n,import.meta.url),'utf8'));
const capacities=[[1200,600,3000],[5000,750,12000],[20000,850,50000],[65000,850,100000]];
function expand([encoded,at,work,orbits,solutions]){
    return [Math.floor(encoded/4),...capacities[encoded%4],at,work,orbits,solutions];
}
function verifyOne(t,r){
    const classes=t.map(([h,d])=>common.field(common.heightKernel(h),BigInt(d)));
    assert.equal(new Set(classes.map(String)).size,3);
    const D=[[0,1],[0,2],[1,2]].map(([i,j])=>String(common.field(classes[i],classes[j])));
    const [first,primeCap,stageCap,nodeCap,at,work,orbits,solutions]=r;
    const row={X:t.map(q=>q[0]),ds:t.map(q=>q[1]),D,per:[0,1,2].map(i=>i===first?0:1)};
    const actual=firstSieve(row,primeCap,stageCap,nodeCap,balancedOrbits,false);
    assert.equal(actual.status,'closed');
    assert.deepEqual([actual.at,actual.work,actual.orbits,actual.solutions],[at,work,orbits,solutions]);
    for(const c of solutions)assert(common.exact(t,BigInt(c)));
}
function inherited(){
    const anchor=read(base+'fifteen-prime-anchor-certificate.json'),five=read(base+'unanchored-five-and-six.json'),four=read(base+'unanchored-four.json');
    const old=five.fields.concat(...four.parts.map(n=>read(base+n)));
    const earlier=threePlan(anchor,old,common);
    const proof=read(base+'unanchored-three-ordinary.json').rows;
    assert.equal(earlier.todo.length,proof.length);
    const lower=old.concat(earlier.todo.map((q,i)=>({triple:q.t,answer:{solutions:proof[i]?.[7]??[]}})));
    return {lower,sieve:anchor.sieve};
}
function makePlan(a,b,maxHeight,ctx){
    const heights=Array.from({length:maxHeight},(_,j)=>{
        const x=j+1;
        return [x,Number(common.heightKernel((1+a*x)*(1+b*x)))];
    });
    return threePlan({heights,sieve:ctx.sieve},ctx.lower,common);
}
function child(args,input){
    const r=spawnSync(process.execPath,['--max-old-space-size=256',...args],{input,stdio:input?['pipe','inherit','inherit']:'inherit'});
    if(r.error)throw r.error;
    assert.equal(r.status,0);
}
function verifyFixed(fibers){
    for(const {abc,g,f,marks} of fibers){
        assert.equal(abc.reduce(common.gcd),g);
        assert.deepEqual(genericCover(abc.map(a=>a/g)),f);
        const lifted=f.marks.filter(([x])=>BigInt(x)%BigInt(g)===0n).map(([x,y])=>[String(BigInt(x)/BigInt(g)),y]);
        assert.deepEqual(lifted,marks);
    }
}
const mode=process.argv[2]??'--all';
if(mode==='--batch'){
    for(const [t,r] of JSON.parse(fs.readFileSync(0,'utf8')))verifyOne(t,r);
}else{
    const manifest=read('./small-input-coefficients.json'),raw=read('./small-input-fields.json'),ctx=inherited();
    const S=makePlan(1,2,300,ctx),ordinary=raw.s.map(expand);
    assert.equal(ordinary.length,S.todo.length);
    const first=finishProjection(S,ctx.lower,ordinary,common,2);
    assert.deepEqual(first,manifest.oneTwo);
    const pairPlans=[],allFields=new Map(),models=[];
    for(let a=1;a<15;a++)for(let b=a+1;b<=15;b++){
        const p=makePlan(a,b,35,ctx);
        for(const f of p.todo){const k=JSON.stringify(f.t);if(!allFields.has(k))allFields.set(k,allFields.size);}
        pairPlans.push({a,b,p});
    }
    const grid=raw.g.map(expand),gridTriples=[...allFields.keys()].map(k=>JSON.parse(k));
    assert.equal(grid.length,allFields.size);
    for(const {a,b,p} of pairPlans){
        const rs=p.todo.map(f=>grid[allFields.get(JSON.stringify(f.t))]);
        const v=finishProjection(p,ctx.lower,rs,common,b);
        for(const [c,h] of Object.entries(v.positive))models.push({abc:[a,b,Number(c)],h});
    }
    assert.deepEqual(models,manifest.gridModels);
    assert.equal(pairPlans.reduce((n,q)=>n+q.p.counts.frontier,0),manifest.gridFrontier);
    verifyFixed(manifest.oneTwoFibers);verifyFixed(manifest.gridFibers);
    for(const f of manifest.oneTwoFibers)assert.deepEqual(f.marks.filter(([x])=>BigInt(x)<=300n).map(([x])=>Number(x)),first.positive[f.abc[2]]);
    assert.equal(manifest.oneTwoFibers.length,Object.keys(first.positive).length);
    for(const [i,f] of manifest.gridFibers.entries()){
        assert.deepEqual(f.abc,models[i].abc);
        assert.deepEqual(f.marks.filter(([x])=>BigInt(x)<=35n).map(([x])=>Number(x)),models[i].h);
    }
    assert.equal(manifest.gridFibers.length,models.length);
    if(mode==='--all'){
        child([fileURLToPath(new URL(base+'verify-unanchored-three.mjs',import.meta.url)),'--all']);
        const entry=fileURLToPath(import.meta.url);
        for(const [ts,rs] of [[S.todo.map(q=>q.t),ordinary],[gridTriples,grid]])for(let i=0;i<ts.length;i+=96){
            child([entry,'--batch'],JSON.stringify(ts.slice(i,i+96).map((t,j)=>[t,rs[i+j]])));
        }
    }else if(mode!=='--projection')throw Error('use --all or --projection');
    console.log(JSON.stringify({oneTwo:first.positive,gridModels:models.length,fields:[ordinary.length,grid.length]}));
}
