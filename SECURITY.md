# Security / 安全问题

## English

Wye's claim is narrow: a program that Chitin admits stays within the permissions in its contract, stops, and stays within its budget. Anything that breaks that claim is a security problem, for example:

- a program or a package that Chitin admits and that touches a file, a port table or a process table its contract does not name;
- an admitted program that does not stop, crashes the interpreter, or uses more steps or bytes than its contract allows;
- a package whose bytes can be read as two different programs;
- input that makes the parser, a checker, Chitin or the interpreter crash or hang;
- file contents that end up in a finding.

Please report these privately: the **Security** tab of this repository, **Report a vulnerability**. Include the `.wye` source or the package bytes and what you observed. We will reply there.

Not security problems (ordinary issues are welcome): a check that keeps its contract and reaches a wrong conclusion; a correct program the front end rejects. Both are documented limits, see section 6 of `README.en.md` and `TRUSTED_BASE.en.md`.

This is a first version. It has not been audited by anyone outside the project.

## 中文

Wye 只承诺一件事：几丁放行的程序不越权、会停、不超预算。凡是能打破这一条的都算安全问题，例如：

- 几丁放行了，程序却碰到了契约里没写的文件、端口表或进程表；
- 放行的程序不会停、让解释器崩溃，或者花的步数、读进的字节数超过了契约；
- 同一段程序包的字节能读成两个不同的程序；
- 某种输入能让解析器、检查器、几丁或解释器崩溃、卡死；
- 读到的文件内容出现在了结论里。

请私下报告：本仓库的 **Security** 页，点 **Report a vulnerability**，附上 `.wye` 源程序或程序包的字节，以及你看到的现象。我们在那里回复。

不算安全问题的（欢迎提普通 issue）：程序守着契约却给出了错的结论；前端把一个没毛病的程序拒了。这两条是写明了的局限，见 `README.md` 第 6 节和 `TRUSTED_BASE.md`。

这是第一版，没有被我们以外的人审过。
