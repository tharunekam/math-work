import {integralSignedWordCounts} from '../../geometry/signed-integral-word-counts.mjs';
import checker from './verify-mixed-terminal-94-96.cjs';
import profile from './signed-split-star-profile.json' with {type:'json'};
const args=process.argv.slice(2),flag=args.find(a=>a.startsWith('--replay'));
const replay=flag==='--replay'||flag?.slice('--replay='.length),levels=args.filter(a=>!a.startsWith('--')).map(Number);
const data=checker.inventories(profile.complete.profile,integralSignedWordCounts,replay);
for(const m of levels.length?levels:[94,96])console.log(JSON.stringify(checker.verify(m,integralSignedWordCounts,data,replay)));
