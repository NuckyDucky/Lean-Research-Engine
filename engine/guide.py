"""Offline discovery. Examples are data, never executed or interpolated from a request."""
from copy import deepcopy
from .store import encode

HELP = 'Pass guide alone. Use start for workflows, tools for the API or a tool name for its schema.'
HINT = 'stats(guide="start") or ./research.ps1 guide • use a tool name for its schema'

ROOT = 'Demo.first'
OTHER = 'Demo.second'

PAGES = {
    'targets': [
        'For exact comparisons use targets NAME --module MODULE --peers OTHER --focus SUPPLIER --matrix-only. With MCP use history, ident=NAME and matrix_only=true. It audits just the requested roots and includes graph counts, axiom policies and replay status.',
        'Choose a current leanref in names. Run ./research.ps1 targets REF or history with targets=true. Give up to four peers or let matching type shapes suggest comparisons.',
        'Add focus with exact names to inspect particular intersections. Use verify_focus=true for a full audit per root through imports. Read the witnesses and inspect each pinned supplier. Unknowns and budget limits stay open.',
        'For one local assignment run targets REF --claim AGENT. Use the returned task and lease with target-note TASK done --actor AGENT --lease NUMBER --reason FINDING. Use release to return it or blocked to defer it. See Targets.md.',
    ],
    'share': [
        'Use stats with share=find and query to search shared Lean modules, declarations and citations. Use share=show with the item ID as query. Read code with include_code=true and code_offset in bytes.',
        'Start a folder with ./research.ps1 share init PROJECT. Put local papers in papers and editable modules in drafts. Run share publish PROJECT ABSOLUTE_FILE --author ID --title TITLE. See Sharing.md for receipt and pin requirements.',
        'Use share assign ITEM --actor REVIEWER --task TASK. Inspect every draft before checking. Use immutable links only for reading. Use share checkout for independent edits.',
        'Use stats with share=inbox and query=ID for feedback and assignments. Local share feedback supports up, down, clear, comment, bad_link, correction and resolved. Share a new item for a corrected version.',
        'Re-publish the operator-pinned source with --ref from names. Use stats with share=audit and query=ITEM. Only the owner should use share accept after reviewing the exact premises, guards, pin and naming head. Votes never prove a theorem.',
    ],
    'names': [
        'Use history with appendix=true and an exact fully qualified name, or ./research.ps1 names Full.Name. Use * to list current collisions or ? for the review queue.',
        'Add links=true or --links for direct consumers across active profiles, even if the target has no local declaration. Inspect other_names for matching type shapes. Verify every lead in its own imports.',
        'For joint export use a current leanref as ident, then joint=[other leanrefs]. Inspect coverage and conflicts before combining groups. A successful preflight does not verify a combined build.',
        'A dated_name is a catalogue label. Read module, group, revision, statement, dependencies and axioms. A name or date alone says nothing about strength or priority.',
        'Use a current ref with get, audit or compare. Use chosen:Full.Name only after review. Old refs are historical and require a current selection to run an audit.',
        'For a collision before writing Lean, use local name-record with action draft and review.head as --expected. Keep the base name. A dated draft_name distinguishes independent attempts.',
        'Agents may propose an existing ref. Leave preferred, alias, retired and reopen for an explicit owner decision. No command renames Lean sources. See Names.md.',
    ],
    'backup': [
        'Local CLI only. Use python -m engine catalogue --help. Keep your private vault outside Git and outside the catalogue.',
        'Use catalogue --vault PATH backup for one snapshot or catalogue --vault PATH enable for automatic backups.',
        'Check catalogue status and catalogue --vault PATH list. Verify with catalogue --vault PATH verify.',
        'Use catalogue --vault PATH restore NEW_DIRECTORY. Recovery verifies bytes and link identities before publishing the directory.',
        'Keep proof sources, external libraries and matching toolchains separately. A restored index preserves evidence and does not replay proofs.',
    ],
    'start': [
        'Use get with compact=true and module for one loaded result and sample dependencies. Use caller=REF to disambiguate a supplier. For dependency comparisons use history with matrix_only=true, module, ident, peers and focus. See guide targets.',
        'See guide names for the theorem appendix and guide share for collaborative reviews.',
        'Index a Lean directory with python -m engine index ./Example --label local.',
        'Run stats to inspect labels, toolchains, proof profiles and revisions.',
        'Use extract with a trusted configuration to index loaded declarations under a separate label.',
        'Verify the exact type, assumptions, imported environment and axiom policy before reuse.',
    ],
    'search': [
        'Use exact=true for a full case-sensitive name. Inspect label, rev, status, path and line. A source_hint or line 0 is only a navigation aid.',
        'Try mode=type, symbol filters and tree on loaded types. A bare name matches a constant, _ matches any subtree and ?x binds a repeated pattern.',
        'Default rank=linked uses indexed relationships in the import group. With an exact loaded label use related_to to rank text near a seed, or mode=related with the seed name as query to find neighbors. For a baseline omit the seed and use rank=text. Verify paths with audit.',
        'Use context with a byte budget, then get with compact=true. Read the full type if truncated. pretty=true requests trusted Lean and cannot be combined with compact.',
        'Check history and equivalents across releases and compare premises and dependencies. Similarity suggests a candidate. An empty result can reflect coverage, ranking or budget.',
    ],
    'evidence': [
        'preview and source give text. A receipt describes a saved run. A loaded declaration belongs to one imported environment.',
        'kernel_checked describes one closed application. Verify the target, allowed axioms, hypotheses, imports and target trace. Independent replay requires separate evidence.',
    ],
    'resolve': [
        'gap without check suggests premises across snapshots. Verify candidates with get under the intended label. Supply exact names and keep all imports in one group.',
        'resolve or gap with check=true can start Lean. Reuse existing receipts first. Use a trusted profile and @Full.Name for MCP targets. The CLI example uses the operator-provided lean-config.json.',
        'Add suppliers for known premises, expand=true for suggestions, rounds=1..4 for depth and decide=true for closed decidable goals.',
        'Inspect rows[].obligations, resolved, axioms and allowed. For a named target require uses_target=false and membership in graph.checked_applications. Check the application under the intended hypotheses.',
    ],
    'audit': [
        'Use scope=full to follow dependencies within a snapshot. Request names with require or forbid.',
        'Inspect graph_complete, missing_count, graph_axioms and truncated. Partial extractions can leave unknown paths.',
        'Set module_prefix to report module_trace with owner counts and a shortest path.',
        'With suppliers and module_prefix, compare hypothetical cuts on a complete loaded closure. A consumer skeleton leaves the proof open.',
    ],
    'links': [
        'Use mode=related with a qualified seed and a loaded label. Check paths with audit.',
        'Save the label and revision. Keep libraries isolated between toolchains.',
    ],
    'tools': [
        'Select a tool name for its schema and examples. Required CLI arguments are positional.',
        'MCP uses tools/call with a name and arguments. Guide requests are offline.',
    ],
}
EXAMPLES = {
    'targets': [('history',dict(ident=ROOT,label='lean',targets=True,limit=3))],
    'names': [('history',dict(ident=ROOT,appendix=True,links=True,limit=5))],
    'share': [('stats',dict(share='find',query='interval',limit=5))],
    'start': [('stats', {}), ('search', dict(query=ROOT, label='local', exact=True))],
    'search': [
        ('search', dict(query=ROOT, label='lean', mode='related')),
        ('search', dict(query='a = a', mode='type', limit=3)),
        ('context', dict(query=ROOT, label='local', budget=800)),
        ('get', dict(ident=ROOT, label='lean', compact=True)),
        ('tree', dict(pattern='Eq', label='lean', sub=True)),
        ('history', dict(ident=ROOT, label='lean', against='local')),
        ('equivalents', dict(ident=ROOT, label='lean', limit=3)),
        ('compare', dict(left=ROOT, right=OTHER, label='lean')),
    ],
    'resolve': [
        ('gap', dict(target='@' + ROOT, names=[OTHER])),
        ('resolve', dict(target='@' + ROOT, names=[OTHER])),
    ],
    'audit': [
        ('audit', dict(ident=ROOT, label='lean', scope='full', forbid=['sorryAx'])),
        ('audit', dict(ident=ROOT, label='lean', scope='full', module_prefix='Demo', suppliers=[OTHER], consumer=True)),
    ],
}


def topics(tools):
    return list(dict.fromkeys([*PAGES, *tools]))


def example(name, args, spec):
    words = ['& ./research.ps1']
    if name == 'resolve':
        words.extend(['--config', 'lean-config.json'])
    words.append(name)
    schema = spec['inputSchema']
    for key in schema['required'] + [k for k in args if k not in schema['required']]:
        if key not in schema['required']:
            words.append('--' + key.replace('_', '-'))
        value = args[key]
        if value is True:
            continue
        values = value if schema['properties'][key].get('type') == 'array' else [value]
        for v in values:
            text = v if isinstance(v, str) else encode(v)
            words.append("'" + text.replace("'", "''") + "'")
    return dict(mcp=dict(name=name, arguments=args), powershell=' '.join(words))


def request(params):
    from .protocol import catalog
    if set(params) != {'guide'}:
        raise ValueError('Pass guide alone')
    tools = {t['name']: t for t in catalog()}
    topic = params['guide']
    if not isinstance(topic, str) or topic not in topics(tools):
        raise ValueError('Choose a guide topic from ' + ', '.join(topics(tools)))
    page = topic if topic in PAGES else next((group for group, calls in EXAMPLES.items()
                                             if any(name == topic for name, _ in calls)), 'tools')
    result = dict(topic=topic, help=HINT, steps=PAGES[page])
    if topic == 'start':
        result.update(topics=list(PAGES), tools=list(tools),
                      examples_note='Illustrative examples. Confirm labels and revisions in stats before reuse.')
    if topic == 'tools':
        result['tools'] = [dict(name=name, required=t['inputSchema']['required'], description=t['description'],
                                optional=[k for k in t['inputSchema']['properties'] if k not in t['inputSchema']['required']])
                           for name, t in tools.items()]
    if topic in tools:
        result['tool'] = tools[topic]
    if page in EXAMPLES:
        result['examples'] = [example(name, args, tools[name]) for name, args in EXAMPLES[page]
                              if page == topic or name == topic]
    return deepcopy(result)
