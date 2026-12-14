# Proof examples

- [fastlz](fastlz): machine-checked safety and functional proofs for the full FastLZ compression library, over its extracted C semantics model.
- [httpd-cve-2021-41773-42013-uri](httpd-cve-2021-41773-42013-uri): Apache httpd 2.4.51 URI path normalization, percent-decoding and plain Alias matching proved safe with clean-path and confined-join postconditions, for the fixed program and for any client, plus refutations of the same specifications on vulnerable releases 2.4.49 and 2.4.50.
- [httpd-cve-2022-28615-glob](httpd-cve-2022-28615-glob): Apache httpd 2.4.54 wildcard matching (ap_strcmp_match) proved safe with its exact return-code postcondition, for the fixed program and for any client, plus a refutation of the fixed-program safety statement on the vulnerable 2.4.53 release.
- [httpd-cve-2024-36387-h2null](httpd-cve-2024-36387-h2null): Apache httpd 2.4.60 HTTP/2 output filter proved safe in a single-thread setting with its partial-correctness postconditions for null brigades, restricted heap/EOS/FLUSH sends and empty brigades on aborted streams, for the fixed program and for any client, with the contract refuted on 2.4.59.
- [httpd-cve-2024-39884-40725-ctrust](httpd-cve-2024-39884-40725-ctrust): Apache httpd 2.4.62 subrequest promotion and handler selection, at decision level, proved safe with an exact postcondition on content-type trust and the chosen handler, for the fixed program and for any client, plus refutations of that postcondition on 2.4.60 and 2.4.61.
- [cve-2016-10200-l2tp-bind](cve-2016-10200-l2tp-bind): a faulting concurrent interleaving for the Linux L2TP bind race, with safety proofs for the patched locking.
- [cve-2016-6516-double-fetch](cve-2016-6516-double-fetch): a faulting interleaving for the Linux dedupe-ioctl double fetch, with safety proofs for the patched code.
- [cve-2020-29661-tty-pgrp](cve-2020-29661-tty-pgrp): a faulting interleaving for the Linux terminal locking race, with safety proofs for the patched single-lock scheme.
- [semantics-bugs](semantics-bugs): five fixed language-semantics and frontend defects, each with a minimal program and regression test.
- [imath-ieee-breeze](imath-ieee-breeze): an IEEE floating-point overflow that the stock Breeze encoding cannot represent, with a second model carrying software floating-point arithmetic that exhibits it concretely.
- [persistent-array-version-depth](persistent-array-version-depth): a three-version persistent-array client whose behaviour lies outside the frozen two-version Breeze model.
- [calldag-heapsort](calldag-heapsort): heap sort proved safe with its functional postconditions, for the fixed program and for any client.
- [calldag-dijkstra](calldag-dijkstra): the Dijkstra shortest-path algorithm proved safe with its functional postconditions, for the fixed program and for any client.
- [calldag-karatsuba](calldag-karatsuba): Karatsuba multiplication proved safe with its functional postconditions, for the fixed program and for any client.
