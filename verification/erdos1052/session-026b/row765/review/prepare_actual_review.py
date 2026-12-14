from pathlib import Path
import json,hashlib
D=Path('/workspace/scratch/448e01ac7b0a/e1052-026b');s=(D/'review-764/actual-review.py').read_text();edits=[]
def rep(a,b,n=None):
 global s
 count=s.count(a)
 if n is not None and count!=n:raise ValueError((a[:100],count,n))
 if not count:raise ValueError(('missing',a[:100]))
 s=s.replace(a,b);edits.append({'old':a,'new':b,'count':count})
for a,b in {'edd657a276dd9848d60fdb94f83d69c3d4a6d5e0842cdfe702f9550b3cd20612':'4dade6a110d4612c0d4201f943654ca779400223690c6976ab325bab7e5f117b','9961a35cfedd64bc6d3a679da295b0ba4c55fcce6e437872938dded9fe412b00':'1c52d0611cf0d8fa39d673dc8f104bd2c4358752eec2cd72301433ea7d953787','dd18efa2d746c04efdf34cf3e921fd02c356181f':'2ba1e51cc184a2efa8ecc9ab2a267b3e158d532d','1f75f9a1e01aaaa0dbe494e5a2203f8e31d7cfa4':'afc4b5c6548fec0c3ce819de850e7b0b280c6b59','8fcf1a00b283c707464dedb3d04a2bd192a1f235':'67392b6362d3415c64b023efec1199f84ac80766','d183cb2b47f4c2129d721d1ebf6ca1ac663470fe060a7ad1d7a8819dd28d0af2':'76f1d4b46550c212eafeaf9409b28cfa9db7fbb299ce4a6b78203c889597f030','733a8feb231069906739533002955426888c8450':'51dc663efd59a08283aa81890889fff1f8e10d61','7193c9368ea66861e579c984a71e0a813ddfd8ad':'c4693d694827d92c8f1104c60363ea7e230ed233','49270745870':'49277660567','151588099051':'151611956684','16743585023':'16747961166','453431744':'453487008','7745962':'7626122','15568594':'15331033','35583787':'34931346','14653':'5749','440':'96','1119':'1120','row764':'row765','Row764':'Row765','ROW764':'ROW765','review-764':'review-765','Types764':'Types765','ram-transport-peer-review.json':'transport-peer-review.json','published-result.json':'git-result.json','published-commands.json':'git-commands.json'}.items():rep(a,b)
rep("trace['row']==764","trace['row']==765",1)
rep("trace['cutoff']==2**51","trace['cutoff']==2**42",1)
rep("cutoff51/1120","cutoff42/1120",1)
rep("'cutoff_exponent':51","'cutoff_exponent':42",1)
rep("len(trace['cursors'][35][0])==3","len(trace['cursors'][35][0])==4",1)
rep("'pending_items':3","'pending_items':4",1)
rep("frozen9961 reader","frozen1c52 reader",1)
rep("need(core['complete'] and core['core_approved'] and core['independent_reader_approved'] and core['check_count']==122 and core['failed_checks']==0,'Independent122-check frozen core/reader approval')","need(core['status']=='SOURCE_BOUND_ROW765_CORE_AND_READER_REVIEW_PASS_PENDING_GENERATION_NATIVE_GATE' and core['checks_passed']==101 and core['blocking_findings']==[] and all(x['passed'] for x in core['checks']),'Independent101-check frozen core/reader approval')",1)
rep("for row in core['files']:","for row in core['frozen_files']:",1)
rep("[a['authenticator'],c['reader'],tram['unchanged_reader']]","[a['authenticator'],c['reader'],next(x for x in core['frozen_files'] if x['path']=='authentication/authenticate.py')]",1)
rep("need(tram['check_count']==46 and tram['failed_checks']==0 and tram['blocking_findings']==[] and same(wrapper,tram['transport']) and same(wrapper,t['wrapper']),'Executed transport matches independent46-check review')","need(tram['status']=='PARAMETER_ONLY_TRANSPORT_REVIEW_PASS_ACTUAL_AUTHENTICATION_PENDING' and tram['checks_passed']==35 and tram['blocking_findings']==[] and all(x['passed'] for x in tram['checks']) and same(wrapper,tram['wrapper']) and same(wrapper,t['wrapper']),'Executed transport matches independent35-check review')",1)
rep(",('published-work-candidate-publication.json','candidate-publication.json')","",1)
anchor="need(a['source_manifest']['sha256']==result['source_manifest_sha256']==inv['source-manifest.json']['sha256']==inv['evidence/source-manifest.json']['sha256'],'Actual immutable source manifest identity')"
extra="""
manifest=js(R/'git-source-manifest.json'); publication=js(R/'git-publication-binding.json'); published=js(R/'publication-log-records.json')
need(same((R/'git-source-manifest.json').read_bytes(),inv['source-manifest.json']),'Retained immutable complete source manifest bytes')
need(publication==next(x['record'] for x in published if x['mode']=='evidence') and next(x['commit'] for x in published if x['mode']=='evidence')==a['evidence_commit'],'Native evidence Git record matches exact actual publication log')
need(publication['candidate']==next(x['record'] for x in published if x['mode']=='candidate') and next(x['commit'] for x in published if x['mode']=='candidate')==a['source_commit'],'Candidate record matches exact actual publication log')
need(publication['archive']=={'path':'row765-complete.tar.gz','bytes':pins['archive_bytes'],'sha256':pins['archive_sha256']} and publication['native_status']=='passed' and publication['root_proved'] is False,'Publication preserves exact original archive and finite native verdict')
need(manifest['source_commit']==a['source_commit'] and manifest['claim_commit']=='51dc663efd59a08283aa81890889fff1f8e10d61','Frozen native source manifest binds exact candidate and owned claim')
"""
rep(anchor,anchor+extra,1)
anchor="need(same(original,literal['original']) and same(original,sources['original/CellOrdinary5749.lean']) and fp(original)['git_blob']=='c4693d694827d92c8f1104c60363ea7e230ed233','Exact immutable original row source remains bound')"
extra="""
original_words=re.findall(r'0x[0-9a-f]+',original.decode()); contract_words=re.findall(r'0x[0-9a-f]+',contract.decode())
need(len(original_words)==2 and original_words==contract_words and original_words[0]==original_words[1] and trace['packed']==int(original_words[0],16),'Both full original certificate literals and actual cursor packed word identical')
need('WitegRejectedCover.ordinaryRows[96]? = some 5749' in contract.decode() and 'WitegNumericInstructions.ordinaryCells[96]?' in contract.decode() and 'WitegNumericInstructions.test WitegForest.Mode.ordinary 5749' in contract.decode() and '(WitegForest.searchMode 5749 53 WitegForest.Mode.ordinary).unresolved = 0' in contract.decode(),'Exact three original statement types still retain base/index/search/mode without additional premises')
"""
rep(anchor,anchor+extra,1)
(D/'review-765/actual-review.py').write_text(s)
(D/'review-765/actual-review-adaptation.json').write_text(json.dumps({'baseline':'review-764/actual-review.py','baseline_sha256':hashlib.sha256((D/'review-764/actual-review.py').read_bytes()).hexdigest(),'new_sha256':hashlib.sha256(s.encode()).hexdigest(),'edits':edits,'native_or_reader_execution':False},indent=2)+'\n')
compile(s,str(D/'review-765/actual-review.py'),'exec');print('Prepared exact row765 read-only actual binding review; no actual review or native/reader execution in this preparation.')
