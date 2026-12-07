'use strict';
const {fixedProfile}=require('./compact-terminal-profile.cjs');
const {partitions,spectrum}=require('./verify-reflected-terminal-through-55.cjs');
const {evenReflected,reflected}=require('./reflected-odd-terminal.cjs');
function inventory(K){
 const profile=fixedProfile(3,K,0).profile.map(x=>x[0]/2);
 const raw=partitions(K,profile),spec=spectrum(raw,profile,K,reflected,evenReflected);
 const connected=(K%2?reflected:evenReflected)(K);
 if(connected.stats.withBoth)throw Error('two marked types survive in a connected chart');
 return {raw,spec,connected};
}
if(require.main===module)console.log(JSON.stringify(inventory(Number(process.argv[2]))));
module.exports={inventory};
