import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {existsSync,readFileSync} from 'node:fs';
import {physicalAdj,blocks} from '../capacity-price-cones/generate-price-forest.mjs';
import {derivePhysicalContact} from './physical-certificate-contact.mjs';
import {verifyExclusions} from './verify-physical-equality-contact.mjs';
import {eliminateContactVertices} from './physical-equality-contact.mjs';
import {boundaryChecks} from './physical-support-and-contact.mjs';

const get=name=>JSON.parse(readFileSync(new URL(name,import.meta.url)));
const check=boundaryChecks(),seed=get('price-forest.json'),nb=blocks({sites:seed.sites},physicalAdj()).nb,census=check.supportCensus(nb);
const sha=o=>createHash('sha256').update(JSON.stringify(o)+'\n').digest('hex');
const rules=[[1152,4449,0],[4192,1176,0],[224,5144,1],[1152,2401,1],[2566,4449,1],[1176,2567,1],[2144,4359,2],[514,4124,0]];
const references=Array.from({length:6},(_,i)=>get('original-price-equality-'+i+'.json').records).flat();
assert.equal(references.length,205);
for(const [index,chart] of [[48,8],[223,12]]){
 const path='checkpoints/root-'+index+'.json',root=existsSync(new URL(path,import.meta.url))?get(path):get('certified-price-cores.json').find(t=>t.index===index);
 const expected=references.find(t=>t.index===index),{record,receipt}=await derivePhysicalContact(root,seed);
 assert.equal(sha(root),expected.normalized_tree_sha256);assert.equal(sha(record),expected.data_sha256);
 assert.deepEqual(verifyExclusions(record.contact,expected.proof,root.I),expected.verified);
 assert.deepEqual(expected.proof.flatMap((q,i)=>q.boundary?[i]:[]),[chart]);
 const result=check.checkContact(record.contact[chart],census.known,nb,index===48?[{mask:8191,size:78,rules}]:[]);
 if(index===48){assert.equal(result.checks,8255);assert.deepEqual(result.strict,[711,1301,375,275,189,29,10,62]);}
 console.log(JSON.stringify({index,chart,census_complement:census.remaining,previous_stock:receipt,result}));
}

const root16=get('checkpoints/root-16.json');
assert.equal(sha(root16),'de31f139cca3c39d93cbeb31dbf7b08c7e03664ba17b444d4a62d727c9405d54');
const {record:r16,receipt:v16}=await derivePhysicalContact(root16,seed);
assert.equal(r16.contact.length,73);assert.equal(v16.controls,8631383);assert.ok(!v16.pending);
const other=[],covered=[];
for(const [i,c] of r16.contact.entries()){
  assert.equal(c.kind,'entry');
  try {covered.push([i,check.checkContact(c,census.known,nb)]);}
  catch(error) {
    if(!String(error).includes('uncovered contact clique')) throw error;
    const proof=eliminateContactVertices(c,nb);
    assert.deepEqual(proof.open,[]);
    other.push([i,verifyExclusions([c],[proof],root16.I)]);
  }
}
const final=covered.find(([i])=>i===72)[1];
assert.equal(final.rays,69);assert.equal(final.zero_pairs,1918);
assert.deepEqual(final.terminal.slice().sort((a,b)=>a-b),[6290,7167,8051]);
console.log(JSON.stringify({index:16,stock:v16,folded:covered.length,balanced_hull_uses:other.length,chart72:final}));
